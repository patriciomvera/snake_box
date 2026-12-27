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
private def s35853 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522861) (lf 9076897093423981297774) (lf 57349)) (node (lf 15637733513) (lf 112162400469046) (lf 15637733513) (lf 15637733513)) (node (lf 178127595208708) (lf 1071941932995690510) (lf 178127595208708) (lf 178127595208708)) (node (lf 16577847527) (lf 9076770938758344933388) (lf 16577847527) (lf 16577847527))) (node (node (lf 10268778629) (lf 3195245) (lf 10268778629) (lf 10268778629)) (node (lf 131403384971407) (lf 8855401009271242670104) (lf 131403384971407) (lf 131403384971407)) (node (lf 1958031) (lf 140748495478820) (lf 1958031) (lf 1958031)) (node (lf 132507192090799) (lf 7674674278363839266836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147925125) (lf 1144003925751349272) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 8265006130714777223212) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288921) (lf 1107999867945271376) (lf 6510288921) (lf 6510288921)) (node (lf 16980549861) (lf 7969822192339821985828) (lf 16980549861) (lf 16980549861))) (node (node (lf 1286299) (lf 109961363914776) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 738675560167014408) (lf 2056363) (lf 2056363)) (node (lf 17114587351) (lf 7969669054559328321544) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 8781623053369664536624) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3309881) (lf 1335435) (lf 1335435)) (node (lf 1044936280432214152) (lf 131954818023496) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 48933703852041) (lf 1130531059751780372) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080992019110461640) (lf 7674584203072756809742) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887797121270128132100) (lf 3408249) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369155862660497452) (lf 7379508363183486566428) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16175079633) (lf 1107976778201088038) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946257) (lf 8560027923010472411158) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 810742501865848876) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 9371765740242601426990) (lf 135802505322663) (lf 135802505322663)) (node (lf 778323) (lf 1130533264412213352) (lf 778323) (lf 778323)) (node (lf 1144050111280365750) (lf 8781623046772594769956) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 4362330141) (lf 123155772080156) (lf 4362330141) (lf 4362330141)) (node (lf 12953559197) (lf 1071941932593037320) (lf 12953559197) (lf 12953559197)) (node (lf 1153045214564942032) (lf 8781442887394336833544) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9482770506746634698944) (lf 9002983986652628320312) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 139654083887216) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1130522263792844822) (lf 7181279307) (lf 7181279307)) (node (lf 132507057873101) (lf 7969930266636251168782) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215988393071165446) (lf 3383707) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 12282405043) (lf 1008900880973791262) (lf 12282405043) (lf 12282405043)) (node (lf 14832836757) (lf 1098975076504469552) (lf 14832836757) (lf 14832836757)) (node (lf 132507192107217) (lf 8707800033984021921814) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5972893719) (lf 1144009973803499566) (lf 5972893719) (lf 5972893719)) (node (lf 3825639449) (lf 9298167918430513791028) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 140753327317100) (lf 2056403) (lf 2056403)) (node (lf 1693418338862825528) (lf 7969786164642314584102) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1466531) (lf 95669054717996) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 828747552983023628) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 8707836055084459556872) (lf 1925283) (lf 1925283)) (node (lf 3227913) (lf 9002983999846767853648) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11208351879) (lf 11208351879)) (node (lf 8707709974640019669132) (lf 6715398552731947221016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472298815690) (lf 828752501791981604) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298240007368016167084) (lf 6051207677487115059220) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004497941) (lf 13690830883) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 900825483422728222) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577667287) (lf 1130534360702631992) (lf 16577667287) (lf 16577667287)) (node (lf 141303419117745) (lf 7969741127546529169444) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 119307280507029) (lf 1144024267454660680) (lf 119307280507029) (lf 119307280507029)) (node (lf 516139) (lf 8855446071655795523656) (lf 516139) (lf 516139)) (node (lf 1810637) (lf 8707493781512778776584) (lf 1810637) (lf 1810637)) (node (lf 114852565098911132447113276) (lf 9076897053841562697766) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10847144912192639614982) (lf 117659421818926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197744825) (lf 698140415144149006) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241445) (lf 6493992581253686394892) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 9003074076237361938520) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 155655) (lf 155655)) (node (lf 12416491657) (lf 138550679928886) (lf 12416491657) (lf 12416491657)) (node (lf 1892567) (lf 1130538755930636302) (lf 1892567) (lf 1892567)) (node (lf 16577781927) (lf 1153051256375050252) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 3211631) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8781505959783715651750) (lf 900805692213149724) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 1130504672680280102) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735727) (lf 8707800032884510294036) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238650343447) (lf 819744752848519196) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633159703) (lf 8265060173910305767468) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384969) (lf 1044953871208480856) (lf 14564384969) (lf 14564384969)) (node (lf 2023543) (lf 9002839860469435924516) (lf 2023543) (lf 2023543))) (node (node (lf 1946329101) (lf 131951596797976) (lf 1946329101) (lf 1946329101)) (node (lf 4362575925) (lf 792718755695558664) (lf 4362575925) (lf 4362575925)) (node (lf 6510288977) (lf 1153003977105915912) (lf 6510288977) (lf 6510288977)) (node (lf 141304359002337) (lf 9003074054247129382960) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 872488965) (lf 3473723) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 123158993305676) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 1130538756333289492) (lf 14564335817) (lf 14564335817)) (node (lf 16040960235) (lf 9002749776382260445198) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293049477) (lf 3506553) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849709) (lf 8265006121918684200988) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353737) (lf 828759096714264624) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 1153012774138593302) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963853893275631750) (lf 1008900885470511148) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 9371846805035894243374) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007691) (lf 1108013062084804712) (lf 1007691) (lf 1007691)) (node (lf 9372058511608756486326) (lf 8707908128071660404772) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6510092319) (lf 11543085086) (lf 6510092319) (lf 6510092319)) (node (lf 16980091061) (lf 1107970729612066824) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 7969822176946659196936) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 9003056044246666379320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3391821) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 6420169582758764707864) (lf 97318390292621) (lf 97318390292621)) (node (lf 1925323) (lf 1130533258909286422) (lf 1925323) (lf 1925323)) (node (lf 130307900154029) (lf 8560262105793049591822) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 16308920467) (lf 918829986595848222) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269854691476) (lf 1130538758212337712) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507192074417) (lf 9076770944255903072278) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1677893641) (lf 1008905283517022260) (lf 1677893641) (lf 1677893641)) (node (lf 12416639157) (lf 9298023804341949300790) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 1108016360619688046) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1024123) (lf 7969822193439333613606) (lf 1024123) (lf 1024123))) (node (node (lf 10773348927598900822020) (lf 109962706092076) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575599) (lf 972862741059141644) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 9076842994153359736840) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 9076843033735778336848) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3408225) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 7379517368183718068248) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472298815628) (lf 972867689868099620) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9298240007367613317292) (lf 6125057704176870785044) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268876947) (lf 16107462768) (lf 10268876947) (lf 10268876947)) (node (lf 101716973625493) (lf 1135012667535654942) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 140749837656120) (lf 14430134423) (lf 14430134423)) (node (lf 9445818463007429755056) (lf 9076545771971115532324) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 101715094446217) (lf 1135030262339436640) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 9372081006510169096264) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 6493893499862860808200) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131228) (lf 8707691961886615994416) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12282290311) (lf 139649654702126) (lf 12282290311) (lf 12282290311)) (node (lf 141300197728433) (lf 1130494775464869902) (lf 141300197728433) (lf 141300197728433)) (node (lf 1099008067021611172) (lf 9002749775282748817420) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3326245) (lf 1153052360986968152) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 15637881009) (lf 117660629778496) (lf 15637881009) (lf 15637881009)) (node (lf 1646665) (lf 747682760227078164) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 6051207674188580175886) (lf 7584161893) (lf 7584161893))) (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 7084324429206577840156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791060552) (lf 1130522264866586662) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16040943791) (lf 9076861015148939018260) (lf 16040943791) (lf 16040943791))) (node (node (lf 30238650327047) (lf 98966985670686) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104703966975552176150) (lf 9298167914032467279916) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272265) (lf 1071975468972752984) (lf 15101272265) (lf 15101272265)) (node (lf 7986798679) (lf 8560226089090658467876) (lf 7986798679) (lf 7986798679))) (node (node (lf 846763051944411276) (lf 94568469331996) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 936833943771676680) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 8781388844198808289288) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304358772929) (lf 9076897059339120836656) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 15771984011) (lf 123159664394326) (lf 15771984011) (lf 15771984011)) (node (lf 14564270217) (lf 1130493676490096662) (lf 14564270217) (lf 14564270217)) (node (lf 9224444023324234301610) (lf 7969741115451901263886) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907278172292) (lf 3375485) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460909) (lf 8265042150715703230492) (lf 12953460909) (lf 12953460909)) (node (lf 1728659) (lf 972874286937866288) (lf 1728659) (lf 1728659)) (node (lf 62129454063665) (lf 9002803823975835500566) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870385950048390) (lf 810743601377476654) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1515577) (lf 7379562419573154644020) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 1071986464089030764) (lf 1810635) (lf 1810635)) (node (lf 7986815065) (lf 1153049058962374692) (lf 7986815065) (lf 7986815065))) (node (node (lf 6510092313) (lf 12885426206) (lf 6510092313) (lf 6510092313)) (node (lf 1564735) (lf 698136016963354636) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 1153022668803866632) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 1153051259327840312) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543626759) (lf 3244369) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 774702701744472088) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241787981) (lf 1107970730551590934) (lf 6241787981) (lf 6241787981)) (node (lf 139104396091597) (lf 8707908115977032499214) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1543675923) (lf 10940022812) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 864790088797028382) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 1130517868027969592) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 1153049058022850582) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 48929945329673) (lf 900819991971561526) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639129) (lf 8265105215404137693238) (lf 12416639129) (lf 12416639129)) (node (lf 6510321693) (lf 1130538762775740532) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 8560262118987189125158) (lf 2089211) (lf 2089211))) (node (node (lf 12148056197) (lf 131952938975276) (lf 12148056197) (lf 12148056197)) (node (lf 17114325167) (lf 1062926486128656396) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1153052355618258952) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 1153051260938453072) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205143286557491204) (lf 3195235) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770711055) (lf 7527136356769936703512) (lf 34637770711055) (lf 34637770711055)) (node (lf 1827025) (lf 1062939682415673380) (lf 1827025) (lf 1827025)) (node (lf 69826572574767) (lf 7969732111551181389844) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516339658901) (lf 89620398456856) (lf 99516339658901) (lf 99516339658901)) (node (lf 6936804533563976614036) (lf 7527055302971760164908) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 1044949473161969744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 7969786163542802956324) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 1144052854756982908) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 9372081019704308629600) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 5534689829625983565832) (lf 6510338079) (lf 6510338079)) (node (lf 2089087) (lf 1153022671488221232) (lf 2089087) (lf 2089087))) (node (node (lf 12416508069) (lf 112162266251316) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620231151800) (lf 1130504671069667342) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7047274535) (lf 7969786150348663422988) (lf 7047274535) (lf 7047274535)) (node (lf 3260711) (lf 9076861061328427384936) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 1138823) (lf 1138823)) (node (lf 1044936280432230564) (lf 139650862661696) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 7047159881) (lf 1130504671472320532) (lf 7047159881) (lf 7047159881)) (node (lf 16175145191) (lf 1153003977508569102) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446959) (lf 6641611578635998052380) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206733) (lf 1130533259983028262) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 6493992586751244533782) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517546408279848181766) (lf 123156241842206) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107859607) (lf 7379517380278345973806) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008925627905540248) (lf 140751984590875) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 135805995245751) (lf 9076734923155465437220) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8117414155484147122316) (lf 105563585773596) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107757) (lf 1044920334828765192) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441489) (lf 1153012773199069192) (lf 141302345441489) (lf 141302345441489)) (node (lf 141303419248833) (lf 8707800052675719594040) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 303109) (lf 3522881) (lf 303109) (lf 303109)) (node (lf 24741897609229) (lf 131956428636256) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 1130500273559961622) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129722466349) (lf 7969786151448175050766) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980775231620) (lf 3473789) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1080969475564880044) (lf 9298167905236374257692) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443449555) (lf 1062946279485440048) (lf 16443449555) (lf 16443449555)) (node (lf 13577312605488242360368) (lf 7969822184643240591382) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31337759301653) (lf 918829992434565166) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 9371810779537410097204) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 1108015258624950299) (lf 1827019) (lf 1827019)) (node (lf 7852597305) (lf 1153052357497307172) (lf 7852597305) (lf 7852597305))) (node (node (lf 417827) (lf 15033171998) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 1130493675819008012) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 9002947931467330224136) (lf 1925351) (lf 1925351)) (node (lf 3514795) (lf 1153056756886061112) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 6936768500368374268044) (lf 7084324427007554584600) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 747687708499165220) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590573) (lf 1153051256509267982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 12080930868) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 864791188308672542) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788950) (lf 1130531062167699512) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507057660081) (lf 1153056754604359702) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5973155865) (lf 1144014371850010678) (lf 5973155865) (lf 5973155865)) (node (lf 12953526425) (lf 9371846814931498893376) (lf 12953526425) (lf 12953526425)) (node (lf 1843421) (lf 5460866824533992112136) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347548) (lf 9003074048749571244070) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368103) (lf 100067235512366) (lf 1368103) (lf 1368103)) (node (lf 4362575921) (lf 1107970729880502284) (lf 4362575921) (lf 4362575921)) (node (lf 7852564517) (lf 6051198665889813790732) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 9003056061838852423768) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188989885655097348) (lf 3228009) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 97318524477583) (lf 7527172385566955733016) (lf 97318524477583) (lf 97318524477583)) (node (lf 1958091) (lf 1098968479434702884) (lf 1958091) (lf 1958091)) (node (lf 13503584177088541573166) (lf 7674638249566820237332) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 12147957909) (lf 819744752580083736) (lf 12147957909) (lf 12147957909)) (node (lf 9002857884217955877012) (lf 8855247897879028072492) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348761) (lf 1071971070926241872) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389566517) (lf 9002803831672416895012) (lf 8389566517) (lf 8389566517))) (node (node (lf 972878684850651272) (lf 95667712540696) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466539) (lf 698136016694919176) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 8707529810309797806088) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 9002947953457562779696) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879637129) (lf 138550545711156) (lf 11879637129) (lf 11879637129)) (node (lf 178127595208776) (lf 1130522263255973902) (lf 178127595208776) (lf 178127595208776)) (node (lf 16040927463) (lf 8707800028486463782924) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 1153052362329145452) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90117) (lf 3359023) (lf 1153055660998295662) (lf 90117)) (node (lf 12416589989) (lf 117659958689846) (lf 12416589989) (lf 12416589989)) (node (lf 1761481) (lf 1130534357884059662) (lf 1761481) (lf 1761481)) (node (lf 1958119) (lf 8781713105571002810380) (lf 1958119) (lf 1958119))) (node (node (lf 110511187370117) (lf 3244397) (lf 110511187370117) (lf 110511187370117)) (node (lf 105015105872015) (lf 9371909843336049639448) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065159822) (lf 140754334023716) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194343) (lf 7969822183543728963604) (lf 16175194343) (lf 16175194343))) (node (node (lf 6641530511650192507012) (lf 89620666892316) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 65424767508519) (lf 7527172396562072010796) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973286937) (lf 1130538760359821392) (lf 5973286937) (lf 5973286937)) (node (lf 16980549813) (lf 8560118002699601379364) (lf 16980549813) (lf 16980549813))) (node (node (lf 1269907) (lf 112160387203096) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 1130493675550572552) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 8707538817509052563464) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 9002983982254581809200) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 1062934734143586324) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 7969732108252646506510) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 3424633) (lf 95118293049483) (lf 95118293049483)) (node (lf 1369155863667154990) (lf 7379517370382741323804) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 123709085556937) (lf 1130538757541249062) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 8781388851895389683734) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782145171) (lf 819749701120606252) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 8265042160611307880494) (lf 135801968320663) (lf 135801968320663)) (node (lf 778315) (lf 1071984265065775208) (lf 778315) (lf 778315)) (node (lf 1144050111280234678) (lf 9002983975657512042532) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 6509813789) (lf 131951865233436) (lf 6509813789) (lf 6509813789)) (node (lf 16980123837) (lf 1130534357481406472) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564909264) (lf 9002803816279254106120) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 1157564758318907584) (lf 9076770962947600744504) (lf 1157564758318907584) (lf 1157564758318907584)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307651620) (lf 139654889193596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679563) (lf 1044920335768289302) (lf 1679563) (lf 1679563)) (node (lf 132507057873069) (lf 8560226076996030562318) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1215997189164187654) (lf 3408255) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12148170899) (lf 810743593928343582) (lf 12148170899) (lf 12148170899)) (node (lf 16443449493) (lf 1130537658700693552) (lf 16443449493) (lf 16443449493)) (node (lf 132507192107185) (lf 9076734915458884042774) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31337759301641) (lf 819754099167117364) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543129) (lf 9298239976024551850036) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 140754334613612) (lf 1728667) (lf 1728667)) (node (lf 1693418338862694456) (lf 9002803832771928522790) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1351717) (lf 98967589650476) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 1130504670935449612) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 8781623031379431981064) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 9076770976141740277840) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1171591) (lf 3277145) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488437388) (lf 6715425574329711493144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990906280989769868) (lf 1130504672546062372) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8855504637150434525356) (lf 7969669061156398088212) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10182836929063844724740) (lf 13691543628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 918839882200645662) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564384919) (lf 1130537659237564472) (lf 14564384919) (lf 14564384919)) (node (lf 9445818464107210014896) (lf 8560036937906308562980) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 101715094462601) (lf 1080976071694614604) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 9298167929425630068808) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 9002641686692668473352) (lf 2072797) (lf 2072797)) (node (lf 141304224719085) (lf 1153055656166457382) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282355879) (lf 123156980039726) (lf 12282355879) (lf 12282355879)) (node (lf 141300197744817) (lf 1130485979371716622) (lf 141300197744817) (lf 141300197744817)) (node (lf 16443613413) (lf 6789140486433576091660) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 9076861052532334362712) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 15637880997) (lf 139650191573046) (lf 15637880997) (lf 15637880997)) (node (lf 1761415) (lf 140754333843470) (lf 1761415) (lf 1761415)) (node (lf 1892519) (lf 1153052355886694412) (lf 1892519) (lf 1892519))) (node (node (lf 1138699) (lf 3244399) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 918820090991067164) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 936839992360697894) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 1153035863748902932) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830836387863) (lf 1134996726765027356) (lf 47830836387863) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 8855355984270085161004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384921) (lf 1130531064315183192) (lf 14564384921) (lf 14564384921)) (node (lf 8523800691) (lf 9076626836764408348708) (lf 8523800691) (lf 8523800691))) (node (node (lf 85837127663780156267462668) (lf 138548666662936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575917) (lf 1130500272620437512) (lf 4362575917) (lf 4362575917)) (node (lf 12986944728738600517712) (lf 6493992579054663139336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304359002305) (lf 9076861030542101807152) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 131955086458956) (lf 15772000427) (lf 15772000427)) (node (lf 15638077641) (lf 140747891441684) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 9076536752677232869390) (lf 15906726091) (lf 15906726091))) (node (node (lf 112710479093893) (lf 3539321) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460911) (lf 8855301932278463594524) (lf 12953460911) (lf 12953460911)) (node (lf 1080987069898653896) (lf 1130504673351368752) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695761) (lf 6789194535126662774806) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386017198226) (lf 1080958479508570156) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076626847213796245654) (lf 9298077843139431333934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 614427) (lf 1130538761970434152) (lf 614427) (lf 614427)) (node (lf 7986913385) (lf 8781695104366632828964) (lf 7986913385) (lf 7986913385))) (node (node (lf 4362313753) (lf 11677319198) (lf 4362313753) (lf 4362313753)) (node (lf 12684992669) (lf 1130538755527983112) (lf 12684992669) (lf 12684992669)) (node (lf 827427) (lf 8560117987306438590472) (lf 827427) (lf 827427)) (node (lf 3195139) (lf 9076843020541638803512) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 7084252369413516525592) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 1071941933532561430) (lf 1663115) (lf 1663115)) (node (lf 139104396091621) (lf 8707836058382994440206) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 3539327) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 1008901980485435422) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134154915823764) (lf 140749300785200) (lf 134154915823764) (lf 134154915823764)) (node (lf 141303419363537) (lf 1153040261929697302) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3825410069) (lf 1080962877555081268) (lf 3825410069) (lf 3825410069)) (node (lf 101717107974297) (lf 7896107283534492270646) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 1130538762373087342) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 1153022670817132582) (lf 1040507) (lf 1040507))) (node (node (lf 12148121765) (lf 112161729380396) (lf 12148121765) (lf 12148121765)) (node (lf 17114341567) (lf 1044920335097200652) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1153049057083326472) (lf 7852597349) (lf 7852597349)) (node (lf 3162383) (lf 1153049061915164752) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 7896026202248525037592) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712331) (lf 1130522264732368932) (lf 1712331) (lf 1712331)) (node (lf 1957999) (lf 6493992585651732906004) (lf 1957999) (lf 1957999))) (node (node (lf 99516339626131) (lf 16912769148) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025317) (lf 1008916274136809502) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577716439) (lf 140754334187576) (lf 16577716439) (lf 16577716439)) (node (lf 16577896691) (lf 1153012775078117412) (lf 16577896691) (lf 16577896691))) (node (node (lf 119307280490633) (lf 1144037461594194016) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 8855446073854818779212) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 8707502788712033533960) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345000124) (lf 8781478938181588418608) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059360903) (lf 100067638165556) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197695665) (lf 792718756098211854) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892455) (lf 7969741114352389636108) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 9076897081329353392216) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 15637815433) (lf 123158187999296) (lf 15637815433) (lf 15637815433)) (node (lf 5973352521) (lf 1130494775867523092) (lf 5973352521) (lf 5973352521)) (node (lf 7584161865) (lf 6124994650483552600078) (lf 7584161865) (lf 7584161865))) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 7379472334386467536924) (lf 1450033) (lf 1450033)) (node (lf 1513271052884082760) (lf 1044926383417786406) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 17114718439) (lf 1153052356423565332) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447049751) (lf 100066497314846) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 7084360467899201519662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272217) (lf 1130534362850115672) (lf 15101272217) (lf 15101272217)) (node (lf 7986667575) (lf 8707800041680603316260) (lf 7986667575) (lf 7986667575))) (node (node (lf 990878240020267148) (lf 95667980976156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 1130517864806744072) (lf 4094074909) (lf 4094074909)) (node (lf 123709890961617) (lf 1153011673687425032) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304224686305) (lf 1153055656837546032) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 106501) (lf 3408193) (lf 106501) (lf 106501)) (node (lf 8633859947400709554314) (lf 131955757547606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012041) (lf 747682760361295894) (lf 15638012041) (lf 15638012041)) (node (lf 1941613) (lf 8707610878401625505806) (lf 1941613) (lf 1941613))) (node (node (lf 918820095354028164) (lf 3391869) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16174686381) (lf 8855337961075482624028) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 1130522265537675312) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488510992464) (lf 9076590800270807924758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 819750800632234030) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 7527136372163099492404) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 1130534364192292972) (lf 2056413) (lf 2056413)) (node (lf 7986815033) (lf 9003074047650059616292) (lf 7986815033) (lf 7986815033))) (node (node (lf 303139) (lf 13422362654) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 698139315498287116) (lf 4362592311) (lf 4362592311)) (node (lf 1925349) (lf 7969930263337716285448) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1153052358839484472) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577741) (lf 864774695634059288) (lf 130304007577741) (lf 130304007577741)) (node (lf 7315529805) (lf 1130538756467507222) (lf 7315529805) (lf 7315529805)) (node (lf 139104396091565) (lf 8781713106670514438158) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10134659219) (lf 1335326) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 918833285130780702) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254295) (lf 972878684984377400) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 9076861016248450646038) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 48932092846101) (lf 1008906383028650038) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953526453) (lf 9298167919530025418806) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 140754334679156) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 8707836071577133973542) (lf 2056435) (lf 2056435))) (node (node (lf 15369412773) (lf 138550008840236) (lf 15369412773) (lf 15369412773)) (node (lf 1144019871287656622) (lf 1130533258238197772) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 893029) (lf 1153055654153191432) (lf 893029) (lf 893029)) (node (lf 3162391) (lf 9076870055333542608976) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188989884648439812) (lf 3342691) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 1958097) (lf 1130533259848810532) (lf 1958097) (lf 1958097)) (node (lf 13503584177088541573222) (lf 8560027921910960783380) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10537345173) (lf 774708756306296856) (lf 10537345173) (lf 10537345173)) (node (lf 9002857885867424759972) (lf 8855220876281263800364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 1130531063778312272) (lf 1777753) (lf 1777753)) (node (lf 9224480056519836713138) (lf 8560081973902582349860) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972878684850667668) (lf 85772107743256) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 96767426125872) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 6789068426640514777096) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529118) (lf 7969930285327948841008) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11208532105) (lf 117659824472116) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231151792) (lf 936833944174329870) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986864231) (lf 9002803818478277361676) (lf 7986864231) (lf 7986864231)) (node (lf 3309863) (lf 9076897090125446414440) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 1044931881714614408) (lf 112163608428616) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5973286921) (lf 936833944576983060) (lf 5973286921) (lf 5973286921)) (node (lf 16175145189) (lf 6125057700878335901710) (lf 16175145189) (lf 16175145189))) (node (node (lf 7453250302387237781643) (lf 3178869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 7084333436405832597532) (lf 62126769446957) (lf 62126769446957)) (node (lf 16174948557) (lf 1071947981182058534) (lf 16174948557) (lf 16174948557)) (node (lf 9372026984762366017710) (lf 6789140491931134230550) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615582834835) (lf 138549404860446) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669479) (lf 7527091332868290822190) (lf 135802102669479) (lf 135802102669479)) (node (lf 778333) (lf 140751985139800) (lf 778333) (lf 778333)) (node (lf 140204310323383) (lf 1153035864822644772) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 2080563215) (lf 109961632350236) (lf 2080563215) (lf 2080563215)) (node (lf 8389107741) (lf 1130531058946473992) (lf 8389107741) (lf 8389107741)) (node (lf 9445746397716005191888) (lf 7674638242969750470664) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 1157564759124345056) (lf 8560262128882793775160) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 138553498501216) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 1130504671606538262) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 9076590795872761413646) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1466419) (lf 810742494416699422) (lf 1466419) (lf 1466419)) (node (lf 14564352149) (lf 1130533260654116912) (lf 14564352149) (lf 14564352149)) (node (lf 13577312604388730732592) (lf 8781478923887937257494) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 48929945346069) (lf 1008901984982138926) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362543159) (lf 8265042163909842763828) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 1108015261108060268) (lf 2056415) (lf 2056415)) (node (lf 7852466233) (lf 1153055656032239652) (lf 7852466233) (lf 7852466233))) (node (node (lf 1351843) (lf 16107044894) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 747682759690207244) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 9076734907762302648328) (lf 1990887) (lf 1990887)) (node (lf 3547567) (lf 8560262142076933308496) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 8707709976289488486564) (lf 7527046284777389129752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1130494776941264932) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307497500845) (lf 1153052356020912142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14161207443) (lf 12215148598) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864357) (lf 1008906378532012062) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856315822102) (lf 1062950677531951160) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 141303419314385) (lf 6494001601647080685604) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 48932092846089) (lf 918844286085726280) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845495992472) (lf 9298239982621621616704) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305037) (lf 5534653800828964536328) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 9076861025044543668262) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10846928735012479320070) (lf 105564793733166) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 140747891376140) (lf 4362543153) (lf 4362543153)) (node (lf 827429) (lf 9002677717688710758412) (lf 827429) (lf 827429)) (node (lf 3359007) (lf 9076843038133824847960) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10268778631) (lf 3309929) (lf 10268778631) (lf 10268778631)) (node (lf 131403519221927) (lf 8855337958876459368472) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663119) (lf 1130537657895387172) (lf 1663119) (lf 1663119)) (node (lf 13503584177088541540398) (lf 8707655917696434176020) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 99516339626117) (lf 900809545872900120) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 1130534362313244752) (lf 5973401673) (lf 5973401673)) (node (lf 7852564533) (lf 9076590807967389319204) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 98966247473176) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 698139315229851656) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 1153002877594271752) (lf 1843423) (lf 1843423)) (node (lf 115457101795695841518534718) (lf 9076734929752535203888) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637815463) (lf 139650057355316) (lf 15637815463) (lf 15637815463)) (node (lf 178125984563204) (lf 1044920335231418382) (lf 178125984563204) (lf 178125984563204)) (node (lf 16577798375) (lf 8560262104693537964044) (lf 16577798375) (lf 16577798375)) (node (lf 3440941) (lf 9076897092324469669996) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3457327) (lf 1153056760509939822) (lf 155653)) (node (lf 11879620745) (lf 123157516910646) (lf 11879620745) (lf 11879620745)) (node (lf 1646727) (lf 1098963530759962638) (lf 1646727) (lf 1646727)) (node (lf 16040911015) (lf 9003074034455920082956) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490004101) (lf 3309933) (lf 13490004101) (lf 13490004101)) (node (lf 131403384938639) (lf 774704900767727644) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 792724804284579878) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 8707691946493453205524) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 774708756574732316) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 8265042159511796252716) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438467608) (lf 140751448268880) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16443547829) (lf 8707691955289546227748) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269899) (lf 117657945423896) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 747682759421771784) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 8781325793804024987656) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 9076770958549554233392) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 729663413244969092) (lf 3391803) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3154485291) (lf 139651399532616) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 1071941933398343700) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 8560027918612425900046) (lf 7449976939) (lf 7449976939))) (node (node (lf 112710479093899) (lf 3449251) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 7379562406379015110684) (lf 11879702701) (lf 11879702701)) (node (lf 132505178579145) (lf 140754334040102) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 9076536757075279380502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145159) (lf 900814494413422636) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 8855337970971087274030) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778267) (lf 1130534363923857512) (lf 778267) (lf 778267)) (node (lf 1112522164304265398) (lf 9076770951952484466724) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 4362330137) (lf 138548935098396) (lf 4362330137) (lf 4362330137)) (node (lf 12685058221) (lf 1098963530357309448) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214430691536) (lf 1153018270757289992) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 1157563658807279808) (lf 1153040264211398712) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238059478307651596) (lf 702645106767003672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 1130531059885998102) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639757) (lf 8707800029585975410702) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1215997190170861578) (lf 3441023) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 12282388627) (lf 819750793317302302) (lf 12282388627) (lf 12282388627)) (node (lf 134155184308434) (lf 1107982273275625499) (lf 134155184308434) (lf 134155184308434)) (node (lf 141303419363561) (lf 1153035863883120662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 48929945346057) (lf 918833290969448500) (lf 48929945346057) (lf 48929945346057)) (node (lf 11511056563710617616408) (lf 7379562420672666271798) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056395) (lf 1099009161364930670) (lf 2056395) (lf 2056395)) (node (lf 1693418338057388088) (lf 9076590809066900946982) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10773132750418740527108) (lf 100067101294636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341855) (lf 936833944040112140) (lf 8523341855) (lf 8523341855)) (node (lf 1089999768121016482) (lf 1153040260990173192) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3293449) (lf 1153040265822011472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 7084360455804573614104) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 936838892849070116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 8707538824106122330132) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 86321931657363) (lf 14362632278) (lf 86321931657363) (lf 86321931657363)) (node (lf 93091568025198314593337364) (lf 1008911876090232862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 1107986671322202139) (lf 135804250415255) (lf 135804250415255)) (node (lf 8892402629997261095088) (lf 8781397866791225835556) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 119307280507017) (lf 1135019267223158860) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558540946620442) (lf 9371954905720602493000) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810589) (lf 6051171642093026263048) (lf 1810589) (lf 1810589)) (node (lf 141304224653501) (lf 7969822198936891752496) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11745419399) (lf 131953073193006) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171377) (lf 738675560569667598) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 7969732107153134878732) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 1153051261475323992) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 15637717129) (lf 109964048269376) (lf 15637717129) (lf 15637717129)) (node (lf 1892487) (lf 698140415546802196) (lf 1892487) (lf 1892487)) (node (lf 1908841) (lf 9076897039547911536652) (lf 1908841) (lf 1908841))) (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 1008892084880654364) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192777) (lf 1130517866820010022) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718443) (lf 8560262109091584475156) (lf 17114718443) (lf 17114718443))) (node (node (lf 47832447000599) (lf 94568939094046) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 9371864818334892130348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509769) (lf 1062968269717995608) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800663) (lf 1153022670682914852) (lf 8523800663) (lf 8523800663))) (node (node (lf 103914386137229) (lf 139648178307096) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 828747552714588168) (lf 4362575901) (lf 4362575901)) (node (lf 123710025179345) (lf 6789140484234552836104) (lf 123710025179345) (lf 123710025179345)) (node (lf 141304358904033) (lf 9076870037741356564528) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 2483101701) (lf 3522875) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 138552156323916) (lf 11745452171) (lf 11745452171)) (node (lf 14027399305) (lf 140754333892628) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 1153011674090078222) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552835717) (lf 3187075) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686383) (lf 9298023790048298139676) (lf 16174686383) (lf 16174686383)) (node (lf 1761491) (lf 936845489918836784) (lf 1761491) (lf 1761491)) (node (lf 62129722695729) (lf 7674638250666331865110) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026202252887867526) (lf 1135001675037114412) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 7084369478396991160372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 140753058881640) (lf 1827037) (lf 1827037)) (node (lf 7986913369) (lf 9003056033251550101540) (lf 7986913369) (lf 7986913369))) (node (node (lf 6509797401) (lf 12080021534) (lf 6509797401) (lf 6509797401)) (node (lf 16980091053) (lf 140747891343368) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 8707691939896383438856) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 9003074058645175894072) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543577607) (lf 3490125) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 7379400274593406222360) (lf 97318390243469) (lf 97318390243469)) (node (lf 15772246155) (lf 1130534358420930582) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823949) (lf 8781623034677966864398) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 95667109314694) (lf 10200834072) (lf 95667109314694) (lf 95667109314694)) (node (lf 1482805) (lf 1080959575597105182) (lf 1482805) (lf 1482805)) (node (lf 134155184259220) (lf 140754334122032) (lf 134155184259220) (lf 134155184259220)) (node (lf 141303419363505) (lf 8707908120375079010326) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5972893717) (lf 1135006073083625524) (lf 5972893717) (lf 5972893717)) (node (lf 12953526455) (lf 8265042165009354391606) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 140753461534830) (lf 6510321741) (lf 6510321741)) (node (lf 1007723) (lf 7969930279830390702118) (lf 1007723) (lf 1007723))) (node (node (lf 11611185285) (lf 117659287601196) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 1130531059214909452) (lf 12819292335) (lf 12819292335)) (node (lf 860261) (lf 9076861008551869251592) (lf 860261) (lf 860261)) (node (lf 3244303) (lf 9003074071839315427408) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852209159) (lf 3514795) (lf 40133852209159) (lf 40133852209159)) (node (lf 61026184060943) (lf 8264961083723387158552) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730827) (lf 1044925283906158628) (lf 16040730827) (lf 16040730827)) (node (lf 69826572574827) (lf 6789140490831622602772) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10537312403) (lf 17046986878) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025301) (lf 1008923970718318622) (lf 134702591025301) (lf 134702591025301)) (node (lf 14967038103) (lf 972891879123910736) (lf 14967038103) (lf 14967038103)) (node (lf 16443662547) (lf 6789194542823244169252) (lf 16443662547) (lf 16443662547))) (node (node (lf 119309428007061) (lf 1135039058432458864) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 9298167931624653324364) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 8781289765007005958152) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513899808129212) (lf 9002839867066505691184) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8486322024707295297670) (lf 105565196386356) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 869299194305118384) (lf 1130500273023090702) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449944167) (lf 6789194529629104635916) (lf 7449944167) (lf 7449944167)) (node (lf 3211559) (lf 1153055659521900632) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 131954281152576) (lf 15637880969) (lf 15637880969)) (node (lf 7047094345) (lf 792718756500865044) (lf 7047094345) (lf 7047094345)) (node (lf 13282160193960349040712) (lf 8707538820807587446798) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 7527046286976412385308) (lf 35737416622125) (lf 35737416622125)) (node (lf 1513271053890756680) (lf 1130531060959739942) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140203773452463) (lf 1153055654958497812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84022336846697872777953286) (lf 105564055535646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 7527082325669036064814) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564270233) (lf 1130537661385048152) (lf 14564270233) (lf 14564270233)) (node (lf 69826975031351) (lf 8781587017975575740452) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282651873428) (lf 98966515908636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107765) (lf 972862740790706184) (lf 8389107765) (lf 8389107765)) (node (lf 141302345474265) (lf 6494001586253917896712) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224686273) (lf 7969930289725995352120) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 1130494776001740822) (lf 128107668971721) (lf 128107668971721)) (node (lf 68727060930637) (lf 1153012773601722382) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607917) (lf 9298059818845317169180) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 1044931880975925296) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992432) (lf 1153018271696814102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 864786796906020910) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 8265006135112823734324) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 1099008061853302892) (lf 1810587) (lf 1810587)) (node (lf 7986683961) (lf 9076861023945032040484) (lf 7986683961) (lf 7986683961))) (node (node (lf 319523) (lf 13690830878) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 698140415009931276) (lf 4362592303) (lf 4362592303)) (node (lf 1990885) (lf 8560226073697495678984) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 9076897063737167347768) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617434119) (lf 3342673) (lf 2617434119) (lf 2617434119)) (node (lf 130304812884133) (lf 900803493189894168) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448781) (lf 140747891458070) (lf 5436448781) (lf 5436448781)) (node (lf 132507057627309) (lf 9003074035555431710734) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 1135006070465789982) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856315822162) (lf 1130522266074546232) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 141303419347153) (lf 9076870023447705403414) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3825410057) (lf 1080963977066709046) (lf 3825410057) (lf 3825410057)) (node (lf 106115288703129) (lf 7527172407557188288576) (lf 106115288703129) (lf 106115288703129)) (node (lf 6241755165) (lf 140753998405750) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 8781623047872106397734) (lf 2056427) (lf 2056427))) (node (node (lf 125906229502117) (lf 139649520484396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 1071941932861472780) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8707502790911056789516) (lf 7315693605) (lf 7315693605)) (node (lf 3277079) (lf 8707908156658962727000) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9740205143286557491204) (lf 3178857) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122169894) (lf 9298023787849274884120) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712271) (lf 1071946881670430756) (lf 1712271) (lf 1712271)) (node (lf 110621361578709332567834670) (lf 9002749779680795328532) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 99516071190661) (lf 783715955561054232) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857885867424759956) (lf 7084360466799689891884) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 1062963871671484496) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 8707655926492527198244) (lf 2007157) (lf 2007157))) (node (node (lf 7969822186296669536392) (lf 10200793112) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564827) (lf 129752774959212) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 7674512142180183867400) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529086) (lf 8707800048277673082928) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15637733541) (lf 123157382692916) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231119024) (lf 1130517865209397262) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7449927719) (lf 7969822179145682452492) (lf 7449927719) (lf 7449927719)) (node (lf 3326247) (lf 9003083094431732973676) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 1044936279761125512) (lf 117661166649416) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7047028745) (lf 972862741596012564) (lf 7047028745) (lf 7047028745)) (node (lf 15638241481) (lf 6493992582353198022670) (lf 15638241481) (lf 15638241481))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430828) (lf 7379481341585722294300) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206729) (lf 1098969578946330662) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 7674584207470803320854) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 139648916504606) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 7896026214343152943150) (lf 135802102669463) (lf 135802102669463)) (node (lf 761939) (lf 140754334449752) (lf 761939) (lf 761939)) (node (lf 140204310192311) (lf 8560262117887677497380) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572064459407374) (lf 112160655638556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 1062934733338279944) (lf 12953559221) (lf 12953559221)) (node (lf 1013431976714764496) (lf 7969786148149640167432) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1157564759124345024) (lf 8707836081472738623544) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 139653010145376) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874766045320) (lf 936833944711200790) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 110016382146554406048989228) (lf 1153018271159943182) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3539325) (lf 1171471) (lf 1171471)) (node (lf 3691421747) (lf 864785690750451742) (lf 3691421747) (lf 3691421747)) (node (lf 16443400341) (lf 1071953478740197424) (lf 16443400341) (lf 16443400341)) (node (lf 132507192107241) (lf 9076626829067826954262) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1677910025) (lf 1080959579020197934) (lf 1677910025) (lf 1677910025)) (node (lf 3825655833) (lf 8855355988668131672116) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 1108015258960576620) (lf 1826971) (lf 1826971)) (node (lf 7047159865) (lf 6789194543922755797030) (lf 7047159865) (lf 7047159865))) (node (node (lf 1368227) (lf 16912449566) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 792718755963994124) (lf 4228309023) (lf 4228309023)) (node (lf 1892515) (lf 1153035862943596552) (lf 1892515) (lf 1892515)) (node (lf 3178761) (lf 8707836094666878156880) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122439) (lf 3490135) (lf 1122439) (lf 1122439)) (node (lf 8707655931444491223180) (lf 8264916047727113371672) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 792723704772952100) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 1153055654555844622) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 1080963973643681822) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384979) (lf 1130533261190987832) (lf 14564384979) (lf 14564384979)) (node (lf 141303419314353) (lf 6789149506826970382372) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 84122774184073) (lf 1008916278633300040) (lf 84122774184073) (lf 84122774184073)) (node (lf 499763) (lf 8855355999663247949896) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 6789032397843495747592) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 1153051258119880742) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10847144912193109418018) (lf 109962840309806) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11806208975238779568176) (lf 140754333827084) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 8707538819708075819020) (lf 15906709733) (lf 15906709733)) (node (lf 3490079) (lf 1153049062452035672) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187370119) (lf 3342697) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403519221903) (lf 9298077831044803428376) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040681615) (lf 1107975678689460260) (lf 16040681615) (lf 16040681615)) (node (lf 13503584176538450182190) (lf 9002803822876323872788) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10537312389) (lf 1080953530968047640) (lf 10537312389) (lf 10537312389)) (node (lf 1499191) (lf 7527091331768779194412) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1098992668690514000) (lf 5973401625) (lf 5973401625)) (node (lf 13724936101522781798452) (lf 1153018272636338212) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 237595) (lf 100065759117336) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 698140414741495816) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 6789077433839769534472) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953199) (lf 8560262124484747264048) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416508041) (lf 105565330604086) (lf 12416508041) (lf 12416508041)) (node (lf 1459221259950292996) (lf 1130531059349127182) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1908967) (lf 8707836057283482812428) (lf 1908967) (lf 1908967)) (node (lf 3457325) (lf 1153055660864077932) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 1153056760912593012) (lf 90119)) (node (lf 15637815461) (lf 131953610063926) (lf 15637815461) (lf 15637815461)) (node (lf 15503909065) (lf 1107970730014720014) (lf 15503909065) (lf 15503909065)) (node (lf 2023655) (lf 9076861010750892507148) (lf 2023655) (lf 2023655))) (node (node (lf 13490135177) (lf 3162479) (lf 13490135177) (lf 13490135177)) (node (lf 7010555477762724118670) (lf 783712100156686364) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 1130500274633703462) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114734831) (lf 1153022669609173012) (lf 17114734831) (lf 17114734831))) (node (node (lf 17044108140563) (lf 783715955829489692) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424633258023) (lf 8855337969871575646252) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101272279) (lf 140754334384208) (lf 15101272279) (lf 15101272279)) (node (lf 1135041812513980596) (lf 8781478931584518651940) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 1130494775062216712) (lf 1548349) (lf 1548349)) (node (lf 6510321745) (lf 9076473698983914684424) (lf 6510321745) (lf 6510321745)) (node (lf 9408965512754617893054) (lf 1153040263674527792) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 117661435084876) (lf 11745468587) (lf 11745468587)) (node (lf 12101532535098593320968) (lf 1098963531162615828) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 109412288176133265261412394) (lf 8781388847497343172622) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112711552835723) (lf 3473785) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751783085) (lf 7527136358968959959068) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 828759098861748272) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913457) (lf 6494001593950499291158) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819738705199775878) (lf 918828892922937388) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 9298059828740921819182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 680011) (lf 1130537662458789992) (lf 680011) (lf 680011)) (node (lf 1144050110474928310) (lf 1153040262869221412) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 6509813785) (lf 139648446742556) (lf 6509813785) (lf 6509813785)) (node (lf 12685058205) (lf 1130537656016338952) (lf 12685058205) (lf 12685058205)) (node (lf 843877) (lf 7674674271766769500168) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 8781695115361749106744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 738671712145571973) (lf 3457353) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 90673421238057828838834188) (lf 6346382606463792283672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980235) (lf 1062934734277804054) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639725) (lf 8781587005880947834894) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1215997190170861574) (lf 3473791) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16308953267) (lf 864786790262095902) (lf 16308953267) (lf 16308953267)) (node (lf 120960776290452) (lf 1107982275759226928) (lf 120960776290452) (lf 120960776290452)) (node (lf 132507192074449) (lf 8560262110191096102934) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 48932092846103) (lf 963869287243235380) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288719541) (lf 8265006136212335362102) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 1130537662861443182) (lf 1663131) (lf 1663131)) (node (lf 1693417238545760312) (lf 1153018272770555942) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10773348923200854310916) (lf 105564659515436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575607) (lf 1130517865075179532) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 8707908112678497615880) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 8707908152260916215888) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3375457) (lf 1237127) (lf 1237127)) (node (lf 26941189349415) (lf 7084369463003828371480) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062970472097464460) (lf 1130517866685792292) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 1153003977911222292) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516071190675) (lf 15033720928) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517816152213) (lf 1080969471201902622) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650899) (lf 1130538758749208632) (lf 16577650899) (lf 16577650899)) (node (lf 9445818464106941382832) (lf 9002758795676143108132) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 119309428007063) (lf 1135024764781297750) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564861) (lf 9298239987019668127816) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 6124958618387998687240) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527037) (lf 8560118009296671146032) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 15503581351) (lf 138550143057966) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728441) (lf 747682759824424974) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443547813) (lf 8560027917512914272268) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 9076870059731589120088) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 9518673074317735018500) (lf 3375413) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 12416589961) (lf 112163071557696) (lf 12416589961) (lf 12416589961)) (node (lf 126458200129670) (lf 738675560972320788) (lf 126458200129670) (lf 126458200129670)) (node (lf 7584161895) (lf 1153056753933271052) (lf 7584161895) (lf 7584161895))) (node (node (lf 2885804043) (lf 3342703) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715618958) (lf 1134992876326076444) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12396716473473078755400) (lf 972868789379727398) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 1153049057888632852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 30238650327059) (lf 95668450738206) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 8855446056262632734764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509721) (lf 1130533263338471512) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800631) (lf 7969930278730879074340) (lf 8523800631) (lf 8523800631))) (node (node (lf 121506572181645) (lf 10469228572) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140541) (lf 1130504670667014152) (lf 8389140541) (lf 8389140541)) (node (lf 141302345490649) (lf 7674584199774221926408) (lf 141302345490649) (lf 141302345490649)) (node (lf 141304358904001) (lf 1153052358302613552) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 73733) (lf 3350935) (lf 73733) (lf 73733)) (node (lf 15772016811) (lf 139651667968076) (lf 15772016811) (lf 15772016811)) (node (lf 15638143177) (lf 738675561106538518) (lf 15638143177) (lf 15638143177)) (node (lf 16040943787) (lf 7674593210272011567118) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552966797) (lf 3219847) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607919) (lf 7527172387765978988572) (lf 132504104607919) (lf 132504104607919)) (node (lf 1990867) (lf 1130517867491098672) (lf 1990867) (lf 1990867)) (node (lf 62129722499121) (lf 7969786155846221561878) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963870386017198214) (lf 1144008874291871788) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653868811560468630) (lf 8264961099116549947444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 140754334580840) (lf 1810643) (lf 1810643)) (node (lf 7986913337) (lf 9076843009546522525732) (lf 7986913337) (lf 7986913337))) (node (node (lf 6510092317) (lf 12214255646) (lf 6510092317) (lf 6510092317)) (node (lf 16980091037) (lf 140754333794312) (lf 16980091037) (lf 16980091037)) (node (lf 13060808272824844976162) (lf 8781478916191355863048) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3227907) (lf 9076861034940148318264) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3211601) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 8264843990133075312664) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1130537656955863062) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 1153040261392826382) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 10939990040) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 1144009971319816222) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184308372) (lf 936849887965347896) (lf 134155184308372) (lf 134155184308372)) (node (lf 141303419347177) (lf 9076843001849941131286) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 31337759285257) (lf 1144013272338382900) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 9371846809433940754486) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 140754334629998) (lf 8389402717) (lf 8389402717)) (node (lf 2072827) (lf 8781587019075087368230) (lf 2072827) (lf 2072827))) (node (node (lf 15369347237) (lf 123156845821996) (lf 15369347237) (lf 15369347237)) (node (lf 17114325175) (lf 1062934733606715404) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1153051256106614792) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 9076861048134287851600) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188963496369373188) (lf 3162467) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 25841409253391) (lf 7379562404179991855128) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027415695) (lf 1130531060825522212) (lf 14027415695) (lf 14027415695)) (node (lf 69826572574823) (lf 7674584206371291693076) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 86321931657349) (lf 734172511369134104) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 1144037459110920222) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650839) (lf 1130522267685158992) (lf 16577650839) (lf 16577650839)) (node (lf 16577880275) (lf 7674638258362913259556) (lf 16577880275) (lf 16577880275))) (node (node (lf 119309428007049) (lf 1144046257687216240) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056381) (lf 9298240000213807661152) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1152999579059339272) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 9076626843361478115376) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11879637157) (lf 109963242962996) (lf 11879637157) (lf 11879637157)) (node (lf 9445602264933595545776) (lf 828747553117241358) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986815079) (lf 7674638245168773726220) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 1153056759033544792) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 828759099600830600) (lf 138551351017536) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436416009) (lf 1130500273425743892) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404873) (lf 8781325797102559870990) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 8264916049926136627228) (lf 62125695688749) (lf 62125695688749)) (node (lf 14027432137) (lf 1062940781927301158) (lf 14027432137) (lf 14027432137)) (node (lf 16040911023) (lf 6125057705276382412822) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 109962102112286) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 7084369475098456277038) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622395033) (lf 1130538760896692312) (lf 123709622395033) (lf 123709622395033)) (node (lf 140204310421687) (lf 9002947946860493013028) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990895282651873420) (lf 100066027552796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 1130522262853320712) (lf 4094009373) (lf 4094009373)) (node (lf 141302345474257) (lf 8781397851398063046664) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224555201) (lf 8560226100085774745656) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 172037) (lf 3473729) (lf 172037) (lf 172037)) (node (lf 26941055131685) (lf 139652339056726) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 792718756635082774) (lf 119311039013001) (lf 119311039013001)) (node (lf 68727060930605) (lf 7674638246268285353998) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707914) (lf 3441021) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174817457) (lf 9371846795140289593372) (lf 16174817457) (lf 16174817457)) (node (lf 16309182611) (lf 1130531061630828592) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510795824) (lf 7674674279463350894614) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13745439023113) (lf 900815593925050414) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655861) (lf 9298023803242437673012) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 1130537662727225452) (lf 1827027) (lf 1827027)) (node (lf 7852597337) (lf 1153051257985663012) (lf 7852597337) (lf 7852597337))) (node (node (lf 352291) (lf 14362001438) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 738675560435449868) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 8707800026287440527368) (lf 1876131) (lf 1876131)) (node (lf 3482023) (lf 1153055657374416952) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 130303739076749) (lf 1008889885857398808) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315496973) (lf 140754333909014) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590605) (lf 9076861011850404134926) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161191059) (lf 11678277678) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 1144013269854748702) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 1044936279022436408) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419347121) (lf 1153052356557783062) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5972893705) (lf 1135007172595253302) (lf 5972893705) (lf 5972893705)) (node (lf 12416622745) (lf 9298059838636526469184) (lf 12416622745) (lf 12416622745)) (node (lf 8389369885) (lf 140754334695542) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 8781713119864653971494) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 98967723868206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592313) (lf 1098963530625744908) (lf 4362592313) (lf 4362592313)) (node (lf 958565) (lf 5534689831825006821388) (lf 958565) (lf 958565)) (node (lf 3391773) (lf 8781695132953935151192) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188989885655097350) (lf 3211625) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 91277957943850287122169870) (lf 9371810764144247308312) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730767) (lf 1130534359360454692) (lf 16040730767) (lf 16040730767)) (node (lf 13503521126143666995246) (lf 1153011674492731412) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10268876933) (lf 810737553325326360) (lf 10268876933) (lf 10268876933)) (node (lf 9002839869819446395028) (lf 7527082324569524437036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288983) (lf 1130533262801600592) (lf 6510288983) (lf 6510288983)) (node (lf 7852679221) (lf 8781442902787499622436) (lf 7852679221) (lf 7852679221))) (node (node (lf 972878684850667656) (lf 94568200896536) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 2056383) (lf 698134917183275016) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 7969660047360073564168) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 8781587024572645507120) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416589991) (lf 131953475846196) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620096901296) (lf 972862741193359374) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798631) (lf 8707691942095406694412) (lf 7986798631) (lf 7986798631)) (node (lf 3375405) (lf 9076870070726705397868) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 1204363) (lf 1204363)) (node (lf 1044936280432230536) (lf 123158724870216) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57730333810761) (lf 1044920335634071572) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175145161) (lf 6789140487533087719438) (lf 16175145161) (lf 16175145161))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678124) (lf 7527055294175667142684) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16174948553) (lf 1130537658029604902) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 7969732112650693017622) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 783720904101576748) (lf 118207768879239) (lf 118207768879239)) (node (lf 135801968418983) (lf 8855256906177794457646) (lf 135801968418983) (lf 135801968418983)) (node (lf 761883) (lf 1062977065811017832) (lf 761883) (lf 761883)) (node (lf 1144050111280365782) (lf 8707836070477622345764) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 2080612377) (lf 117658213859356) (lf 2080612377) (lf 2080612377)) (node (lf 12953559213) (lf 1130533257969762312) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 8707655911099364409352) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564759124213952) (lf 8781623057767711047736) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 138554572243056) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 1130517865746268182) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1153022669206519822) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9961448981879698046982) (lf 3359103) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 7717969971) (lf 918828887084204062) (lf 7717969971) (lf 7717969971)) (node (lf 16443482329) (lf 1130534360165761072) (lf 16443482329) (lf 16443482329)) (node (lf 141303419363565) (lf 1153022669743390742) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3825410071) (lf 1135002774548742190) (lf 3825410071) (lf 3825410071)) (node (lf 4362543157) (lf 9298077846437966217268) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 1130538762238869612) (lf 1728715) (lf 1728715)) (node (lf 1693418338862825560) (lf 7674638259462424887334) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1400995) (lf 17046683678) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 1130500272888872972) (lf 8523341879) (lf 8523341879)) (node (lf 1990891) (lf 8560262102494514708488) (lf 1990891) (lf 1990891)) (node (lf 3211529) (lf 8781623070961850581072) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 8707709976289488486540) (lf 9297933715856727310360) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629901) (lf 1130500274499485732) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 1153056754067488782) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 13423108168) (lf 1220629) (lf 1220629)) (node (lf 64325524299813) (lf 1135007169977434142) (lf 64325524299813) (lf 64325524299813)) (node (lf 14967054551) (lf 1071957876786708536) (lf 14967054551) (lf 14967054551)) (node (lf 132506789224625) (lf 7674593222366639472676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 8265105225299742343240) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 7969624018563054534664) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050138345532) (lf 1153052357631524902) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10847144907794593103878) (lf 112161863598126) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115691389105) (lf 698139315632504846) (lf 106115691389105) (lf 106115691389105)) (node (lf 16443580645) (lf 1153003977374351372) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 8781713147352444665944) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13490004103) (lf 3391851) (lf 13490004103) (lf 13490004103)) (node (lf 96218744414351) (lf 8265105198911463276568) (lf 96218744414351) (lf 96218744414351)) (node (lf 1826959) (lf 1130538757407031332) (lf 1826959) (lf 1826959)) (node (lf 16175194347) (lf 1153018271562596372) (lf 16175194347) (lf 16175194347))) (node (node (lf 12147990677) (lf 1134996726496591896) (lf 12147990677) (lf 12147990677)) (node (lf 31339772796967) (lf 7379562415175108132908) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 1130537660848177232) (lf 6510288969) (lf 6510288969)) (node (lf 16980549875) (lf 7674674287159932289060) (lf 16980549875) (lf 16980549875))) (node (node (lf 253979) (lf 105563317338136) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 1130485978969063432) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 7674521149379438624776) (lf 1827031) (lf 1827031)) (node (lf 141304358887615) (lf 8707836077074692112432) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15637880999) (lf 109963377180726) (lf 15637880999) (lf 15637880999)) (node (lf 178127595175940) (lf 1062934733740933134) (lf 178127595175940) (lf 178127595175940)) (node (lf 15638257831) (lf 9002983962463372509196) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 1153056760375722092) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p35853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464e13581dea3230a8c14e86a3046a3c4c78d8763231f199422783faa31b175c1ff518b8e763c5a8c4c50b217d00160268117000a01d28c3c13d00e94616184916ca3071cf439b8eff05da3c5a8c0c8650f8945fe303832d80ba103a195c32b06e20cb28bec03b229143760d990dca2f7017430184df081d45b60da916ca2f31fbc8bbc89d0f9945d6271840ea2e700540088126a2e30044094516f836a077c88a8074a2db17c402a81e0827306d406881390602078408b916b8fe20bee44687d485ef0bec1b482f6a2d315648b3c5790b39459607985650991458e25091618af61682251c4a30cd142061e89080825f0e3c1c4838b15f504ae097801b025519a62ac85110b39199633485b30cc9457e45c87fd91321ff2400c8bd207a20ec400515d8aca064a8adc091016145663758706a2af15642ce5155879a0c928a9c5c3004945460698128832f06040cb514f905e21f20e3c1b3006209040e341978aca065a721ce371c8a1ab4721514d812203328a5c57f0a91452604880b4a28f1d443a7879e8e4f41441c286f105951c8e39185bb0e4d45160769132a28706f40f6c60903d945060fe8288a19f0f24867513f8ab2437a89ec36b06e6169615883f28b47169429685a2a277232c416c365107620b289cc30f226f231440cc8a5103144d6300877d0e4144ce2b2900aa26306040cb477f8efe44be1e4869aa25b0244059512b837e08a4012512992ea25cc0d18986a24f06040c280b2a1cb405c8725125812a02ca891c30303c13fae1e483ec9f473fac39c87371f453fae7da873d1fd544861608384a23f1cbc3968f9aa23b0db41bf8258a23706f430285c4a23306d409e830900de445e0f0911590de1ef2889c0730fc31f84888c8af0f7d202e44e880aa21f18540ef910d90de21d2429c86510a5442e4568806a213089c1435107942a268c0d089baa20b066c4d951038b8a1d4c3778548a203268c0d189baa1ff0cf41a18b44a1fb14443d250fb876a0f7287cc8b711471d0c3dac7b5114543de2a78758a1eb14d42a38462951306cc0e34a4d954a2a240d28a4c8eb71d243ad50f380b20222878c975034225fa877c4b90a911d663a48758a1db26144be811312e930366068b7d026a2dea606c149027a3032875c749072a1d6a874c5f90c4107160d981c520e21002873c1a513751bb63a986eca1cb0d6408150e38b9a10541fe50e18886118a86fc57b0b391bb63768548a1bb0b642e78035039102ee381876a816f02dc00980baa1b7158423150d98ea2160438e8782a1af1c0437f85c4a1ab1d2c3868772a1a70e6431d875e8edb1d441e5857d0f221e0c30083a30aba1db4868c6290f5943362be90cca19f089c153828ca19b1d443c890cb87961e12864c5670ed91eb63a7876b0eda1bac1fbc5e30b890fd61fb836707e91eae00787ad0f55116e04a845b0169431e80d8866a0af0a9c82b50c589de42ea861c3d10f0d43062e781c6a17f12b427850bd89c2103a85dc323214d42e630390b78dd60c7439250b5858e0e12859c2c1064d42c641f83fea15f034c09647878ea21e1a40fc88d103d42b62b085488f9f22bc3e750ab90ea221e456888688e311ac23884e90a91300e6018c010a91210e4328842a15322bc3f050a78dd61c92852c2cd06b5428e2718429081d428606a83848fd3138439247b38f661fa204dc1850135218e4468862a13f156c221849908c542760e68024a13711d4239828ca13306f40f640d981b2049a84bc0d3024d4256251859c8fb3157c3ec509387560652848c0fd01da0092847c0e901ee0092846c4751959422e2df8706a113089c14641958aca0652843c561098d42161ac9083873e0ac41f65075830241d2840c7510b061a643c2507f837a182c0f6507d87460fca839c18120e51f4644687d091072274441507b8e9e1db283cc8af107d41de00085d30c7a0ff4441889d1081215e46088568ff322d43fc485d90da217242dc7b510b541b60c0906ca0eb15a4839c3a1032d41c642188650fcd218641f88af10c1403e2b4900ea0db15ac836506f907e22bc43b506d875e065a835c6f9072a1d72834c6290cc141561559054a0cf22fc35b5065844e0a22831c5fb0c414186113865b039e096a82fc5b10e4141763008720917f22fc4608890912f40ec31b88b90d6e1ede3db8896a0770e5c81d505ba03622c282cc8c31166412282bc39f07d941261c99048a0ab0d641f6501586aa4052829c379052141460df81c10709413e113825ea09b04840b85039a0722882825c74f075a19743b7502d8e9240b2824c7490aae1be43ae5047876640c23ebc8b50fad411681a83dca08720cc408c8b51021410646f8024a07f0af4172503d8c6e091281dc5570c6e1d7a81cc29b139140de3a4833f0df20f743ad9035916620ca819c3a701e2402a818c2bd061d40be1a88176a05b155c3ae502b81f205e2814c7df10df22b43f5483991960f743ddc7bb10711ea63d4886f0b5d409e1a8902580f604740bb502384ee231c402c8991009200e4608802a043034c012501f895a132280ec893116722d445947db91821f6a3eec86d0fb9406e46088bea0330da4193501786a640561ce83eca0270e9412d5011917e2304418500f830202bc3ecc3ab032d1ee63dc87d8a01b0ebc2b58195830203cc0ca500b83020652804c08702f1) (ReplayFast.packedGroup 6 0x103a364c7ef113a1f343f588ad100e1ef4267804f1e2216ac01780631c4209a4151806f034a031a267cf111dbe07fc00541398ac21322005c1391e1e3bfc8c581391e1e3bfc8e48f110bbe1bac78d800b1dbe3c442fe800d08221b2402e840f09de3a7402a82131dde188434e8eff232246b436291bd099d04e678886c900ba203474e85ab1e3217f40068411081e134409c8efe8d93002c76f8d8f009e1f2c03380631d3a1b24017918f1e3217dc88c518f801a3c4420d8f0f0bba3c4c2da8eff1d3a002c76f83011c42013c2fe84e10e3e1dc48d386d3836a17d4139862503c2478c33e46c99dfe363c3e580671d3a002c76f830100c6388402781b51e2217f400684110c42085c34e86c90da63c5478985f504e618948f281e08f973bfc6c78f11001a1f2c78b872f1e3216ac3e9c41b1e1d1f2e00684111e2217f400585df0c42471410b400b9e2208046c7800b1b1e3c3c20d800c80173c4400581fb1ddd002e78880691dfe16ac78c91a5001a104478885fd0c423bfc034880d1d3a01342d58f19060a00bc8c7840f09a2474c710806f0f7a22b43e587d3022e002c061826d2345474e00684111e2217f477f80690b563c6420784dd0afe319c632847b0a9212fc8e951ef8fde22743e691daa37b1b1436791bc910322bc44051ed888615228f5c2151b1d47a645687ca9117227444551e7847e174c22b863ca217442c15051d1836a47428f2c67723c71fd4417888ea3c31fac45687bd00dd477e3c691dd8afa16828edc19b018d028611f8457014146d61ed82a2a34b177c8e948239182208c1b251178faa22343e144698ac211a2006cf11001a445c0318e2100ba363c0338e9d00d23b7c02491b5234a3c3c0a280770f7e1f144578865107e1fcc8d085a7235146968da842f036a17f413491a50f8a21943f991a103b617dc2fa82fd1e323c5427087230e4a1a1c2da8620a22f019c02e80691b1e012476f8eff1d3a050c18091170bee3c6401780750f7e1f144578865107e1fcc8c68f171e36177c37591aca3b30f2c3c783f2a37b3c543128f12a34306d48d051958dd61c7a46fc5dd0c521af433141398e3239bc1008edf00aa17dc09c471982d6188e01e8088801b00346c78f110c46085477f46238bfa10cc207862309de3c6440691bc8c47085477f8e9d0bfa10cc20782011dbe0c0402a82131dde237c4ff832b0b561c64787873b1e2e3c6c2ef86210b8a46b434e86c50c46133e3fa8f15105e17d413591948997132c29784cea3af0e7c12c51d582b23c3a8e9c72f1e2d0466446819b0faa04628e8c1df0546442e88587eaa39b0dac14351c3878e0c941b483eca37b1cd478751a3a3463c528d9c8ad0fa546c618081e0a357110c2415123836a448a8c8c303060246cc78c518f8286056c74e880d1e1d18f6312863ca2eb034408b50bd80824082406c5fd085e45d23b3c5bd004918b627385488be746ac03a45ab8bf610bc85e432183c61c8a006cf11001a16ac2d383211e3217cc76f804f234a1f1443287f323a517ce1908f190b8e47548e191d11e1d175e2c187868643169c2d583211dbe013c8d287bf0f8a22bc432883f0fe607840ef82fd239a46c477f84ef222e3a72190c1fb1dde17cc2e391d523863c3c0ad8077237a1f14432880d0f7e22bc41f81bd0b8e47542fe8c6718ca00bc2eb8f170dd61714314862b0c5a3c543b3831f20fe46c4390826509ce13ac1e891910f0a15241ea87630ab21e9218fc31f06420e123b3c5c70ece1c1c1d2918ea38717f421791c2a1fb1d8c38390fd059a0f541a251d58ba63c4a8e9c1e103be0c0c8e68efea3a307fc39a8efea39f055c03b4317862e0e12438c8af10e216ba87ec76321f942c645790b0a38b1b7478d51bb829239ba006cf11001a46ec78c91c51dfe07fc76f81b5009e17dc8d287c510ca1fcc0ef91cd84223bbc13582691e2a120471051cb836a013c891c5f7224547168e28f0f2376472639a8f18a38f18a4331407780ee000403c51bba37617cc8e28f0f02b646dc000804d00f23a743df84ef064622bc41f91b0a38b17f421785dd238542be0af90aea38746f431051c18fd622b43de91a4a37f46ac03951bd8d9e3c6a006cf11001a46ee76f91b9809e46de8d591a4a36b084477751b389de3a728d6c1b50bfa07842fa8f150d8a1df431084030e3d00362f981bd1e2646b4006907ea36317f439286eb235e3c5a006cf13001a3c3c2fe8c670e6a1cec78d8f191e2e177c37591350b8a08bc2248630a223444441f51af805e46328d6c00d1e1e056c39a8f1906463a74026807723571efc457883f235300bc1ff400d8bfa10bc20784e309c23a7478c804d234a1efc3e387c50f7a22bc4178865115a21c444787f30fa6003476f8673836a17dc18481e0801b17f4217840f09c23c642718e9d001a0c142f9400d8bfa10bc20784e11e32138c74e84d1001a17ce0ff8efe801b01340a1872f022e3c5c78d800d0bbe188434e86c51e2a18942f986730e1616ba8d3cf150efa3c6a8d2c02f00e5445e0da81430602445c03b51a38d8a3c6a8d0c26903bd46762f8814500ea3c6c3e387c5105e219443e87f30c2a1a7434f919d1e2945ae8538f16822b06d409f8301022a45ac0f0519f8a7211828cec1b503c246140ef82fd1e3209948cdc6010efa466689a91978b7e1a6a8cac88f0ced)) (q (ReplayFast.packedGroup 6 0x704165476f8e9e1dba403c39b20591f362c187cc8f97181c3e547f5879e43623f5c06920fd12e62b3904a801b0de41b983268017269c3878996800b0014006805918ca002c63387eb0266223478791fb0862138c28c8f190fea103c2ac857b0bde1ccc3958edf0c063bfc78b81b51e2a12e42a4847b1c42083c02982731dde1a9c0ef91d10fde06948d847f5800a00340fe8eff0c161fac02c840f09c647523f5c005001a0164005860d18ca319c737888d1e1e05948fd84e30a323c6420785590af617bc399872b0b6216e430586031dfe3c6c78b8edf1e2a12e42a4847b08863884107805304e63bbc35391d30fea1fac41788ad111e201c90082a1150208d437287930ccd39be00284311e1e2236006800b0e7a1cc439b8eff1e323c5c43ec4ef2171098e225854884bb09741b582628fab14c4241400d800a003477f800b0faa46f478747d5a3d6003600281fd1d3a3b7c8ce800d1e1e015400585f1036a47fc77787d51c42120478a86a704d6077c3fa882f10fa223c33b85a9083218523eac00b00aa17c40da826923de077a006c005001647ec78c800d0e563c5c09a91f4801b001402a91fb1e320c24005820f1dde45b43fa87f1105e223444787d52402045c068800d1cdd4806005800523f63c64218805d0be2134420786031e2a1a9c135870d0cf547fe1078004a33b002c77f919d1dfe002c00291bda3f646f28bdc43100ba180c8bd840f09ba11e48fec4bf0a9147ee21884e122fd47e6314865ea3e320bc3fa51c98efa1c8a8ddc19b011a0302788c6011e21443e0da826b0d4e443a8d8d177018d467639e8f0ea307180431485c49e2705940954d8f8b9a208601b83fe8f8b42c443b4079863204aa002cd8f001610746c780791dbe013c03c8edf0f8a00147878d8f00161cc439b8f191e2e3c6c27786eb1d3a46c473791830b9a00bc8ce8f130bc61d8c3834079904201e40fb8eeea363002c01591f9107f1efc457883f23911f1641080051e1e363c00587310e6e3c6478b87c521723a723e2c00b0e623c6439b8f1723463b7c02781450cea002c8d18edf0f8a21943f9916d05fa181c85351a38c120c6c8534821800a47ac7874065a32e1c7a002c00b1b1e019426884e11e32138c74e87331dfe01e477781f71dbe461418487eb0fe222b444687bd0faa04f4002406580f23bbc6c780651042013c8f8516b836a09cc0ef4821a2d6363c00588211e321cac78b84c3234520868b591b11d3a019c0328d8f063a46ec41051b19b1e45ac09e8820a2d71efc457883f1b1e002c267c5cd235101960058eff237a01e47778d8f099e013c026804b1dbe3a74710827900c9133e2678d8f02aa208633a8d8e899f01e47778d8f0016133c027804d00963b7c74e8e2104f201948de44cf80161f1443287f3104246f4303800b099e45ac17e83231e2a3b7c2f681e1836a0782410cd8f1d3a050c41050fd836a17c48d848218f8a219441087f30f8e20bc43e800b0e721ccc78b8f191e36181c37584cf22d60bf478a916d0bda3b7c034840f0b9a185434e869f1e26178c87e51f5898639ba8f8c1f71dbd46ee85791baa2d7002c39c8f171e361bac788c77d0e3d19d6017807483db055403b406580ca06f419181ec899f002c39c916a8007000c0394079a3e2363c267807900160a4c306821b0cea3a7427791f5001519d60058425028a01dc00591f500d2002c21287c7105e3c4483f8265111e21f4305800b0e6e3c5c78d86eb226a1c8478a87710bda1a9c33a91f78b521852788cf11001547ae8f5800a9e230c6c8fa4079a3e2002c6c784cf084a0a4c306821b00d247dc74e83191e2220bc3e390af1cde00ac0a88078a3f300ac0a880749e233c4400551f780d2002c212814500ee1f1c4178f119e2247d63988f189e23223c78851f3819200928f8c00b099e47ae39e8efea3a7182c3018edf1e2a464e0da9192a39317341ff51c58be246828dec7331e3146b62e685ed0d4e1852267c4cf1e1d469e45687eb22d946963158548a34739bc015814900e9133e149800b0c1a088410d84cf1d3a059c8c8c31909c604aa267cd8f027a363c026829300161834110821b099e104403485cd005e01d43df87c7115e20bc41f887d111e0ff422791911e32138478851918016173420885ef0c2a1cac34e86ad0d4e3c6c78b8f131e2a453e2f186290ec6197a788c1bd00160c6c0f6872304ca1a643b88f150bda1a9c33d47d38f8e453c30a44cf9b1e0a4c005860d0436133c17e80690c1641fc207857f09c23c643e6841d0fa520368a787c68fa71c3c51247cd8d32430a364c6ad0c2918b68888074899f01342678e6f00560344034860b081e134408b87d5111a1f0c03744cf80d2182c20784e11e32002c006c72b09863c5a005cf11001647ac788800d099e3a74033880d0fa5133e3e684cf001a0c2478c86c90fa513ae275862c8d931f3417e84cf009e06d40058f110bfa003420885ab09c2018c39287231c4216d431082110d3a1a1c77786c91e2a09a42fa81de8f9b0034788841b1e1e1f3474e918f80ce20323e6cf1100160844777802f099e013c0da87cd00c6388413481db0fd622b43de918b827a01ba25dc4bb0a911f360068f1108363c3c267804f036a16ac78c85f70f9a078223fc47f0a911f3609e802f0fd622b43de84cf009e01ba3e5c06709de) (q (ReplayFast.packedGroup 6 0x39842f887310e6e1b4c736910d221d39b62f88efb1df2435430390a710ea0bf48d348cd87ee086400788cd0009384628084f71309233603f8411086239b44668e111c461cc439b8e2b217238a2736ce971dc21cc439b8ee921723b9a466c5f1119a39867788dd9a21e1ac488648cd8be2014c39887370b9a1b4c30a887710ea41e4437883b221e078473590af1d311b4e35286b11dee3bec77c8aeb1df90fde007820f119a04146ec8e251dc63c0c18084311e3a412c39d86071e5a3cc43758aeb0e4a1c7c7958771079e160c369832509063ca40e0844907ed3766107800f1cc2233400780051bb2083c76e873d08623b82535c147060a29aa6ecc20f1bb217c42188f0120961cdc3038f091e1a1bac3928f110e3e0bf4783877122da09cc35291e30cf53766028841106021cf42188dd894d7134c53548cd841e003c4668e251cc3387c2188e60919b003c4668ea1041e3a6c218873d1d3d2336466800f00fe021c0428431025239a600f80d301b6131c2b08565016537663998f250be2078439c886f1e463c9c43a86eb21aa3c443528f20919b083c007807f010e001421888cd22a2376473881591cd937660a5814d1e01233609488cd019e034c06d8ea31cd237647398053011a00cc76f4ea3919a00dc7518ee11bca3c7402991f49d47131c2ac8589130d003e8e9800e9d3b00cc82b4aeb8dd63c42007d1ef001d030609f8eec801f030474e800f15d63a8c70851f79de2134c77d51f5811a3b7a060c0051d3a2bac007805d21a6103c2f58ea3018147562e688b49d47260450e810b136503067508e971d46014c13986a503be1fbc437888b10ea47dc33b400f801e030400251d380b63c52830d061018d471629c85a0a37b09a478d400f800a3a7457591bd00ba022438c803b001d46f69008004a20b017404450c98742402a835c0372319398639e8e2295d7432474e805d22fe3bfc78a8aeb02de47544d9832b238a474c8de89fe95d73a74864906b00ba434c78a8eff22fe00143ea8aeb02d2017420785eb21a63bfc00291f50d3a441473091691d4147d688291f4a0d741ac71150c9800a3a74900816f2191432e3628620a19301748bf8eff1e2a0cac8659207219210548f38f03060226ba906c5fb2329482e5038113146548262b481929dbf3b7c82b516f8b4e0ff2060d1ef2195003e02e8eff1e2a45bc864808d036a014c9038415006639cc8f380d1018245dc0075207882a3a82835c05d1dfe41ac7125205898e480e29f8462a0ff14e42ce4ea590522102737c30113fd2bae195907f1d4a2bac7378f1c9d4b3a7c7528e970b120c0c5a64aeb83361624575520180ba3bfc20984151e3941ae8bf87311c55412e825906aa3ff068c4cd51f59d463a7c75086a50b122d828f7c05d1dfd47ae223809aa3cf066c75051d59c5638943998e1ea3a7066c74b51c583363a6a8dec30106063a928d8d07907f5467622a83fc9ddf01640944e9d80b23bfc74e4edf8f4e20f274ecedf002a0164094805921a6001476f8015233a059474e87d51ddd467602c841302523a760b181651d3a3c028bcd06f21a9443688690d4a2df10546f35169a1aa173401b87c49dbf016477f8edea2bb15ec28c50af85fa42ba88fc44b09053b7e02c8edf22330594044510f80a6471286cc5f103bd43562e68614a1a7180c20750cb882a3892864c4151dc53b7e76f80590f9641fc0b18088a183014c13481df22f2031a851c6b10d523caa83fcf0120d73c2c3988f02a0c345e40ed505788aa438a825c7350e7a3cba823c3cd064d40f63cc83f4a07702341398f1b818645e40ef47d5a1be15ec3ea4edf80b23b7c0444f178e663bea539c55922c1293e5398a570342293a76fcedf02ba059402c8f169d3b3a7478e4f1985fa04c278bc40f0b7a180c012844b090614dc29684c69dbf0cc402c8edf1e1e3c56305840e9e1f086477fc5fd081d3b7e08d8165042607e476f8f1d0e6645fc7924edf800a1cf476f841313fd3bbe2c48a1e9dbf3b8c18187cb1e5d3a763e58e6f8e663c926c7c04d22311b4e02986d2822b17c408a48c1809e45ba44bc749112d22d62f8910e8d93172436440658c020192457c399207922b602591c4914b1a8c8f3489d809e468244cc72b223d21fe0d990c090e71d2486940bb8e9e02ea3b6c76d219921b62b990d48ec31d243b041c9836607220c5c17d031521ae1999046833b05fc0ce41db836a076a0efc1b503bd07760da81dc8eeb1d2c3ba477b8e961dea3bbc74b0eed1dce3a5877290cb0a9483048518e9240ea426c74920d51d763a4875c8ebf1d243af47798e961de241dc4191b1d207641d881c909721b4435482f90da21323e3c82f0f8d1ec643287b09093226442548479132211a409c8a51025189e45a86268f5f22d43d7482b916a212240ac8c1102920a644e88508f9322bc3e447a7915a1e9a313c87f0c4d16be43985ae86cb20ac1b24827904e0d92412c82906c91ebe4128364801f1ebc00747a78f4e003a3d8c7b1001d38860c0915c98cf141c8b441c78baa071a632c74f21912a061e49056911f1d44865488d80ce428a3ecc1810fb103760c180dc8de71d4c3794233837e08ca3c0c7510f011e0e3a887828f0b1d443c24191830206420c9c181032506660c0819883af06ec0eb46318eaa18c23b5c74f0ed51da63a787688597) (ReplayFast.packedGroup 6 0xc040f04f29811a46f2792c52d09e13c8e07c901e9e2f42a443b86149d3f12b48a547cf8ab2131c29b859c89db00e42ed83ff05b2046642287b30391041e0c48990819f41e47844009819e01647f18e6f1f160024013803f00763cd4703823b01c6041c7f88eff09d213b411d85db1a7e34ec87e8a8908263ca43f187e71f9e395c405884308d611cc20085491fee113c136855905421a742554107883243f2071c41121f900260678fe3020e395c02c8e6f1f1604647ad8009082210cc2168ff11f9e17342f886b10c2a39cc43b8e0720f20244825883b1e6a3a440dd9020801304647ad80591cde3e2c044813302ba058c7488faf07b63a7c7f8820d08ea3cd47e7848105b200d47fb826b0bea1aa415191d1101200243e780e29d3f01648308088823339bc7c5811908ea08047e78ff109021ac420f86e5144104660fe8faf08663c8a083c0cf1fc602f408384331fe23c9478b410780b202240b18faf1e4639bc7c580590112058c7d783db02ba3a4469f8d3b040217f477f820d1eb613a42768f3500a609a416c8035020e46842d385f503923fdc3ef87e308f247a44058549018604640468e0682330a7411a80c301163a7c2b480b0820f1fb43f790a91016072415185c70d3a1882067ce6f1f163b4c0838e070076033c72b805100ba3cac7f8843304023bfc0448f5b09a204cc10a82691f5e0c040ed81190fe13cae7f18f2b0be23c5e78b8f5a9e57017476980cf1cae01440838e0700763f8c7378f8b1e563d6c13481df0fda41e4792808910763cba792c4111e493cae7f18f1783fa3c5a17dc4b101b9033e0838e071fc6033c17d8f5b03fa080485c42fb8822474c79a84331fe23cb42f8904a819f3f8c76981071c0e474c79a8e6f1f16033c7d781fd042a3d6c7f880550b9e0bec45a8f2a85f7107c79840cf80ae00ec044813301223b4c7378f8b06621cf47f882011eb60cac02a830123b61fc417d8eff09a2045c06780251e522542865c5f92195476e0ed90ab84d63caa3f2c2011eb5041e7f181071cae42ac3f291d38412083485c47e5813a39bc7c58f3504ba08ec79489c88fa31f943e880e2a1fb176c87e8a88a1573f8c04384111da639bc7c590ab1eb6474c7d78209042a3cd47f880310476173c2f8887f215221dc30a842d0d623f3a8e9c331028e0c04195897ca15702747378f8b03fa07cc7d78f3504ba051c11d8976820f42ac04390ab011a3b4c028809d086610b47f88fcf08d200cc22a8e9d11c226d44c1883d020e1e9a8e4c97912fe0a544bb50ab9da63f8c0cd90ab1365469e1cf83ed06e6097a855ce6f1f163b4c0cd90ab1e6a083420c8ff0a21b44ec3ba50ab813a070c11d825d135139be73790aaa177066c4da4f25885a3c92737c20f1f5e39bc85d8e91042608147f88f3521ba173c01a90fd8fce210c1ff4e6fa1fa3f3c7378e5700a642ec74882131fe217c410782051f5e3cd486e87df10de077c13984731fed43f610984151fe142ee85d8fe300ba10c438c50c1a152072285dc213041e42e678b8ff09e5f3cbc74850af80260332794c4131e6139be1098ff11cde10547984e6f84263fc48578e6f1e523cc623a8fce9e471cf47f84e6f9cde084c7f84e6f9e623c8c7f1816f02ca3ebc76981f91eb60cac2188e6ea15f17c4855c1f91eb541860b18f169e63015c04482131fe210c4798505784f20332825c0390b9e185443b907921520ff4544844f046a45f2798cf231fc53cbe39e81691f5d3cb6796842d1f9d3cb63528f2b89023fda794c03f007a00ec79a8e911c0e3a7473988450d621ecc7c590dd041e3eba792cfcf1fc6395c6ec8f8b1e47083c78bc73d1f5d3c2601c83fe9bb317c46ec4f07882210a47e786a521a93c0e40b830e87f700dc1fd4ee9819a078c0954e73a2f23a7225dc4c10975389630490ba863b0d3c1f6400f863a39cc00784331c4a10c471181fd0e7a387a773c50109293b961e383ee9dc71ac43528ef69dc30b041784edf845e1712063c5370a7e120a062c0c7000e031276ec0dd00493a9678b8eec9d4309b433b4e9f853a030c11a808b01693a6e2dc865e9ce7003c7398e9b1d3e001435885cd063a003c20884310c163a840fe8f009d431ccc39c8f251e463c9c3758aeb0e3e3c843b885ed04da19ec85586149d37001474d8589063a003c21981fd010e3c0c0ac83f7130d3a6e0028e73063a003c74d8ea09d4701448ed4ea18d62183420881fd1c22125441488790e7a1cdc8258f0d1e12435457585ed1e0d3a7e21884331e3939ce0078e73063a10c40fc8ef09d37021c0074e739ce60c7274bce9d08aa3982739c20103fa07e4779873d1dd939c62c484949cdb14dc2634e6988a6438a730cea509251da62ae87689c53015487e4de7908220a42c484908da70bb426243f78af619a218ec00f0866003c03f8087010a0fdc10c86d31c4a3b8c779826908620c746f385f50bee3cac7978e291c4a014c17e91e720c138ae3778f109bcf3b8c8f390c0863b379c2fa85f71e563cbc18e8e29a3923cc26f3c053237a02340948e691bcd23362ac84c68da70fdc00788cd0da6386c70e8055082210c471187310e6e17347158e291c5a22d45758e268da7001400783f7119a104421886d31db63b8435887310e6e3ba47738eeb0c0e1bac575871f1dca1dc42f6826d0cf642ac86a46d38be2)))) (q (q (ReplayFast.packedGroup 6 0x17b40048dcd00ea1efc3de918120f242a4437887b10fe072430a82350d3a1a9c3528f8b1f9e3ffc2ff8f5b03ee3ebc39e8fe31e0e166425588c1889e0ff22ffcff701163fc42f690d903c2099419b82b907d63eba2d4c08b1fe2063c79a85cf08fe3fdc2f688c10b521efc3de9181215221bc43d887f0392185411a869d0d4e0d047c58fff0bfe3eba460c13300123734026804f1da63d6c0ab81551fc646447d745a988fe00240398dcc831f11fc0048dcd031e395c0258073031e395c7fb808b1fe217b43de91811182221c43d8f8b0d4e18542d48ea0831f010c048818f1d2211fc23a847b1a723e2c126914922b615a42304d399fee022c7f884751f9e1a9403185ed0012373414986e51442100c5198d391fc63c1c43d918100e601dc026804f02663b4c7748f5a9a731a940a880770f8220a427b8494831f00246e68043037634e472b8063012200940698ed3009a11fc03987c11052035c0458ff11fee34fc69d847504fe3f3c0c786a50926113c8964d3988fe34f469c8f8a9a7b00246e6804b1fee022c7f885ed0d4e01cc8c0887b21a934e60048dcd009611fc03988c180123734025808b1fe23fdc3de886f03de3d6c13990d88cf7056c03b4679826e01d22ffc3eb057207dc13290d91eb511fe004802f1b99023e0ff8fae8117022c0048dcd08ea3f3c0478001009a013c7698f5b231e3cbc7f1842100ee1efc83c85ff08ea3f3c0048dcd231e3f8c21081bd00c6474c23f8e071d22024485e408f811611d47e780091b9a105c7fb88c11f1600246e6808f1d2200ac830806f0f7a21bc0c68f5b0f7e41e423f85ff83ea3cd223fc0091b9a00ac2ed83fe811f022c23a8fcf0012373423f802f011d11fe00484171b99023e4608f8b1fee022c23a8fcf0d52018c0048dcd00e61ef43e0886f101620a40c68f5b037a11fc70380910082023c01280d31da511fe22a8492811f04147fb88c11f1606347ad81bd011611d47e786a900c617f40488041011e426401281f501ae0b140ff847f06520d9c1b9825b0926113c05c447f9a7e34ec0c7827f88f611fa0c6c5f52325023e02088c11f163fdc04584751f9e1aa469f8d3b04ca0a84151823507aa456c1ed8faf011e0a0c879408f831a0104048806320a2009406a80e501d60e1413f832f06b5022e4608f8b1fee00246e68e57011e3ebc045886f0cde07fc7ad45ad892620a43e0408b811e3ebc2d680091b9a012c3de807300de00246e6841b1fc6463c04545ad80123734016820b1e69023e0048dcd005e00246e688c11f163fdc136804b1e621efc3de90a910de221c3378f5b0bfe19e404785ad0d3a07d479a80c505ae3fea337c5f511390b5e16d91e6818b177c310408f91823e2c7fb8d3d1a7209b40048dcd00963cc43df87bd0f82202c8f480c50186023c8da886f215215dc1e2866f0eee46844618f5b03ea3cd42ed81c905ae0b3c3d746798012373402588c11f163cc47fb87c110521044215842f1f9e3f8c3548e708b5b19e42d6867a9e6300246e6806f02b6050c79848c19fee44644608e0703f63d6c2fa90fd23c640ec72b51e38012373423a84171f9d43f67fb81fb1eb600246e688c11c0e44648f18fcf215643f28fec44f23eb176c1fe50ab8bea00a485551e3840e478c79a51e78bb207228f1c0091b9a23047038029223201cc8edc7bf20f2474e2ed919ca2f71114318514b85820ca288cc0091b9a013c0fd8f5aa1e73d6c2fa81dea173055c7f148c184223ebc85c8ff703f63d6c2fa80091b9a013c1038f35118243cc0ef827321fb11d472b50f38012373401691e0918300246e68fcf082e3fdc0fd8f5b0bea00246e6804f040e3cd401682111f5e42c472b8091118242e403a87bd10de3cac769805f019942e600481551b9923060048dcd04ca055446050b18bea013c855c27300e641be88a81dea0c300246e6813702a23cc6769918f1fc53cbe0048dcd03fe463c7d7815b1fc51f9685887be811704f4769400980121f9402e803b01163ebc0b7843101111f963f28e069cdf20a424947e581163ebc7378f8b041208540fe8f351fe23d6c2e7823b00621f7c3f1886f1016443c72b84751f9e1ac485582a08117002404587e5231e3b4a794c16521e51f96045820d1e6a00e42ed800904023d6c3f28331020a0c04795832b0fda42a479681c91d220d040b5897c95b30f1c80b47b183362b62045c08b1eb6016c7f880091e5e3f3c21b87391ff634fc69d8f1509ba137c23591fc853f0ff48378614811701747f8808b1c0e3cbc7e78e6f1f161f9423a8e57022b014c794408b80123fc439c8ffb1e5e3f3c21b87191d2200dc0ec81b50b9a39bc7c587e5066200ec044813302ca08641ed8ed30bce01541808f2b01a21fb43f787f10fe61ec408a90791016207c045819b068a395c16680cd07fe075c1328613046a0a7a797c00908623cbc79a8f3103e63d6a798ce6f1f1600243f284150d6239cc703803b21aa21d44378dd91e56395c769805722313cbe3f28e6f1f16002439c8ffb082a1ac486a8877215243742618e908fcb002469f8d3b0fca3fc439c85ed1ff645ec7fb47e5801239bc7c587e504023d6c2fa8ff7231e12047698e5700aa0c0413481da8fcb1fbc8bb87e5001239bc7c585f51fee463c2408ed31cae09a47514031806208ec5444f2d806e0b640e44f2b80aa) (ReplayFast.packedGroup 6 0x485216fc2df144948de1728813116e1d728ffc39f032a4662721c3cb073e1e2c72183f2a33347fc50f4e43a0da15ac129907a85bf0e7c9249239246e2a0415883ed078e0dcc1b8869d0ee20fd43cd8577078a1adc4ff870f0eee231440c8fa713de0cdc15e82df061e0c34306819b03b2086410f807b143e068c4cd900f20da286c2558257229a122c7214fa78396387c7b3c76304b50b7e1cf923724922a0415883f50d3a1dc41f68373078e27fc4ee86710aee0f143878777118e1edc7b388c50f6a206446183710e961adc3a2874109e61bd470f89ef05be3eac7d386012331387e0e582f285bf05fc15e830f061a04140cd826702ee1ebc106807b05be09648a68e1e9ecf1ad4319825b0396073c4f783371ed6432c7b3524986b21ada91dc39f054e479a91bc6b7246e492491d5237a49648e435b839f246e0d3c1aa819524a2494c5b181a31569492e3ca8a20a46f1dc41cf879b246e2d8c0d18195156948de15a924b073e0fb41e3923724a2494e2bb9193118622cc9298ab120922cea929c1a30a9e21345505251969a068c551524b873e0fb41b8924aa49f201c926c0f90dea0bd2925c0f903960bc2924c2b5144148e635b9239248b0d6492252478af2143c2cf524585620fd291dc35907e948e691c86b706b21e645108a810aee0f1491d87790ce22772921c0f906e20bd291dc7971446230c459923b13360e6c2ab875f0c6618d450d85590a26126483fd07f08c948ee158923aa47f144c2ce523b813a230c45987d7073e0fb41b8923f1336201c824855703161bd491d89eea483143c86f523f8736266a91ec0f905e948ee06f82f4a4731adc91bc39f032948d60308024a46719c452650218b6a4082918c57b0b3d48be2ac85a0a45b099c18646b78d6e2602915c55f15c148a6329907aa44b22ec425858aa0cf1c3c18746b7834a283415886b6949b419c3bc46b7833e266c0d38a1f0fb2028c0998a4d0abe402c02081a5141a15ec90a8a2515c2288435b866b0ce2277486780cb228a410235bd215144a15dc1e2855f2016403c50d92250b42167c1f983f5090a0f241e3833113ba27fc08486b71446130c3b552278e1e3b6235bc577078a154c31a87791186231446388c9116620643db87dd0ebe1adc0ce835d04d20c2a912c55f0f2e1de451188c30aa622cc4269223a42627ba910c82b08b12b863cc916294ab26cc0d28980949b0e7c1d58a4d15c206ac0d08a5495c329bc0cf8ae0a43f457c121521d900a09d290dc8c31166213290cc3ed242f0dcc12d521587961e441f9521381fe402a908c70f2009483e82d875ca40f1d0c900c7b5118947be82d9192a3cf0f241f951e381be46fe2af90c8a3771c543bb51b5821a0c3a8c9c3bf23231c3c3bb51878a6e13128adc2bd104543f62bc90fca23315642cf50fd8a0e167a879c7b5116d42f642e88c8a17322dc830c7b50e8d3926724819b1d8d212645c884908b1415e2f18707204316fc32f4fff878a06743bb81051ff71c241944ff783c60a1a7f8c63b1c113f8e2af90729567067c5594fcf878e0d3c1f84faf8bb600c27c5c43323dd3d6e025806e9e6b053c79687e100ed022e02f90208013022c24080089e63169c0ef40d581aa0b2a797c5cf005a1efc3de90a910de21fc0e490d9072208946e64e57805a444c7834dcd8be2013c86c81e1057a0eec412c277100a209269cc5f10b9e1ac430a462d8c5a4632047c80f05c900260048dcd1a72395c025802f00e61efc83c83ff1a7200246e68e57009600bc03987bd10de023c7ad85a70bb617348d08f351fe2081c7c54f09833626ba69cc08b0012373420b8d389dd3043c3d542718b9e00b42f8804b0f7e1ef4854886f10fe072445690d903c20af41c8826f04e23b4e41187f704893a460158ed29a7f1fcc208918100e5023e69f8ff1011e34fc7f880091b9a3ba479a802d1cae012c79887bf21520b5c7fd85df20f23a4404586050c4210442ed8f089dd334fc0fa8ff09da7106c1ff4d3f9a7e00246e68e5700963b4a748c0091b9a395c0258ee91d2134fe04580091a7e3732783c5cf00613ba60048dcd083a3b4e01785cd237d3a460458ff10d8a3ffa738c80b05411f4e2e787d28c5f18bc1194e07805a01ca69fc4231a7311cc7e747d18b9e17b43538f170061063e014804b00e5022e3e880091b9a063c703802901163fc441f8d391da61f440c78e071fee022c7f885ed0012373469f804f1eb601dc7388fcf0d4a39ca738c60b0012373444690b89a7f1f440048dcd031e381c01480729a731f440048dcd031e381c014804d230e063c703808b1fe21efc83c8d391d3a3f3a69cd18110f6022c7f88ff71a7e1a9c69c8f8a9a7f1f447fb808b1fe217b486a4d399a723cd40048dcd009a1f440c78e071fee11d472b90ab03de3d6a69cc0091b9a01343e8818f1c0e3fdc0458ff10b9e34f469c8fce9a7b00a42f686a50fa71f4c0394d398012373402687d1031e381c01480730f7a47a423a91bb1cad1f460048dcd011610747f845ff88d616a626f84dd0a91063e0458ff10012373420e818e88ff1f440e4418f9fee022c7f885ed001237340c78f350b9e16a423f804f1eb617fc0fb8f8b0d4e185443d918100ed17fe004808b031e08840048dcd08fe012c72b8091009e3d6c024905688ff16a40458ff1031e3cd42e7847f1fee)) (q (ReplayFast.packedGroup 6 0x2d160788b4c825f29ec4d98b45025d2d5e2ae857d0f1216825aaca210c72286a5a6c3af20152cc61d78b3120d92d168068a92966311746324b278aba4a12097c351025d2ade1ee90110eed04be53d89b305be2adc50683b7025e2c9c81c89ef13922c8c5114b2785be26cc53d8ab714412c8e31b9036956f2a4c2af8ab7094e144c86f4ab786622a4c2af89ff0f1a458a4ffc17f25822adc1db812f13de27244ff8a2314360af457fc6f90c764a5481b88b1116e208c409928e956f2bfc5988b57168a2d645aa83990df215dc8c9905b25292a4e4cd81a1141929ee16f89b314f647bc5494ab587961e449714ab1902a203a551c55d25652a862a7884c95270d645508b07257e4b945494aa186b22c8c5938a21056e4a8c1fa878f15460e841ce8aa095470d6418e83ed06e20ec4558819515462adc92881a30aee1c3c5b18777118622cc9274ab1832a2a82551c19515624a1c55a8ab7154615c42a791931653230c459924d0eb92c8e5918b27964e1e645104b2786b20fd415b8a2096472c8c5a68359164e288415b8b2907620fb2594d05506b20adc95191d9063a2da45948b5f169d2c9e5918b4d144241541ac82b725460c745934b5f844a0af48ff4b27878a15c41c8817f2472464496688c3118a089440888190f6a4aac5934b4d87424662591c2cd06b205fc5b082b725460fd45b1878f16ca0f142bb8b2306d20d9c1d08ab124a6412492888b120361ddc384870d065204845af4b238722415418e8b23169a089496651ef94f626cc8f79262a0ab0f2482a5263a5ca46628f7ca7b05be27248f78791219a498c33586b714464a1c31b899b10a222e43fe835907ea0a4c155889713ba121494c91dd013e156c50d46b78f220e8c2ae876b24ce4bc428786b6a3df289453d92e514f60b7c4e491ef25e60d3c4d98577078a266c42888b120364b643bb86710e121c344ee8a1d02424bde0f1832aa5e7288c978c3a30f2e3f3a8f7c9ff136615dc16f89c925e24bcc8f78850a5e70b7c4d989c90c6e4bcc1cc89b30aee29ec8c988c311661d7c2a992e5155e15ec28992f589321672979c3990aee152c8f7875ea5e34bc42ae8a22a5e3288c3cb8a7b25df15ec976c5130b3d4bae1d1907aa5d3230c96c52e78a5e13c2972c3a10329498e2af83a120160f2c3c8857d24c60fc2971c39d06aa0fc2970c297044a18e404f8244a5bf1f2c78a83269ca33b340cd8e50a5bb19c496c52db82420ca296cc3c50aee1de2965c57d0b3d2cee1e5878b07e12a8655081a316754b16225809aa50f0e641cb8ab4a44703c40c84b058c6a2b862458a4c95272c140d18a92956f2adc0d18b6494f726cc16f8a7b15c226040d38a1f250e488a959c79720f54a1e2af83a1139218dc96287971445488e57082df136629ec4c081a7143e3f8c1d0855f20164acc2bb83c513924b2c9438a230732126491188b120361ddc38690df0a0e2872911c75b0df2488a943c7970ed641ec22e9286a5972724020809d1436452405a809325b24b2c51152d98aee0f141cc85530ebe22c445c901b0ffa1de48c992990cd627fc4ee83c705560a328cbc5bb232d4b5e2a9875ea5ab0bb43834ed3844a3b4a966c74b0e1e0af489d8776a5670e840c08a1f0abe3f8c8058041144a1d443c8857d25664772919c29724654b2e3cb876b098648c2961c6f101a92b8696189b295670e741f84a7b93664b345708ab314f52b864d992cb0ab226cc57092caa5a71c34968d0f9100d4b3e3a192010eed4b364d992cb0abe2b8451051dd8f224772965ca1f034e2602964c3c724f14b1e41187f704854b16319863720f6288a961c981033e266a960c74b0e922da295fc2b720790b4e169818aa57b157c8b152bb8ab2458a95cc4a70ab6477a95bc79921fb156487e5133874244ca95ac4590a46162a959c59f2563116c25d52af8ce21dd2956c1e305114aae15e83bf0df20cdc38782e30e820c340e1860d03b20862954c36b06ce0da40f182890efa0c9a953c2bd066e0b8a952c3a107e14a8e3ca92a1856e0fd294fc5e70bca1dba94ec3c905560fca94dc3c9055e0fca8c8c56f23214a66112829704894a5e2b1876aa52b18ec2a98760a5270ebc83d52918aa621ca944c44308c11fee1c5928910660f741b0835f048a0b9440987faa5131fe44089288a51f0d8c11b82e2a51b0e2c14d88af06c240da945c35f05c94a26122836305c94a1e26185a2a50b1e4c8b152838386086a327c1eb22a9190e32786430b894a061dc92498ae6492293fc3b90eed0c761e3831ca4fb1be4930527b8a26168a032c325064e048403242df85be26ca85ed0bd09ad49e61a683eca4ef0af419b9236a4eb15bc8c95273856a476292ac55d075a15f43c483cf20f61e0c3c2864724a948a61d69228a4e319c43bc526f8b4616742be879ca4db41143ae526b8aee464a934c63507ba40d43af52658abe4992933c57d0f12167a932c7d92016010405180e50049498e0b6859ea4c30af491b525f83b20c3291bc395246d48a62ae9228a4bb157c80552598e1e1ddc900874085bf0b7c92c8a0ca4b715ec250859ca4b3068452a90931335495e1c78635206d495630087aca4971a2c14452298f2648a2924c70d0eed48e60ca9250a3ff05fc3a4854f072a208c458884c8d6f43341e5857d0f06180485342df8d6e47fc1cf82df0562) (q (ReplayFast.packedGroup 6 0x7d484d8cbd198e0cbc5f58ca7190a09cc1818b1a80db14d42a38467000e2ef465c845725560db41bf825f00da00fc0228b89182a041c653814f14b6071c0e88af6838f305429a8543114a2c0c20e84c70a163bfc65a4107910a30541758af70416229465a841d160501b60038bbd19724aac0138c5d08ae174c20088450f66071a003d2ab06da0dfc12f8007179e01b45ce803f250e041a982c4551395041e01e8c230302041a960c47517fd01b600392ab179e009c0368c71008a4c1468f841d261a120469886a70bda39cc960530d800e4aac0138bcf00da31c402293051a3e10745ff818f0f7e460483c887b1d3a33d48d6930988e634c2982c06d18e2308c98287bd10de4c2495985ab001207d41058c972246336a984c04f03ea325a982d30526034c1c686918f188d01b69848faf0fce210c8c087df23d201b40c791d3260101b620b806d19ea11cc23a8d3117fe4c2e046826d01854c267d787e7230201dc7ad841726014c1e026813700dd4c160a880771eb61084980cbff258311d467a50778a8614d4050c03d098d001e1b6837f04be4aac003907701414a162cc83f2a22340a40e340a18142009c2a3836d0a6a0dec5bb803f007a119c9438bb722222f2c44292852582020410a8a5b17820bc41a08af6a56714d42a184c6a50b17e421c86c78d8e0312888c87f0fce210c7348473178941de00390772556009c2398bc50d5e4b042e984171cc339841fe507786da0dfc12f80a1847e151c29a80a0952b115c20e83fc914b060454a85350a86038452d8515098d221629a8543099922061fe87c9a22201ca003c37f110a0994955836d04be001c01387c90d464acc5bb803f250e2edc2e982a11512202685488088f93151c29a8bd5047e028623384571395001e1bf8375110a0a3413292ab004e001c94388a50baa2a243f1880b05421a8c3579302800f0dfc1ba888505120a34955836d04be151c29a8467008a0994013800701421a8c3e4888126012bf618c91728f931a8c03987c110160a8411f928503ea2f2a050cbd5047e115c0e881e303e22bdc57e833719bd001e0039305260e01dc3df87c120f21f24405907701422f5283bc04d0d4641dc150823f1766174c748860b07fa2f2444692c0a60f01340c18133260e41dc094804d20ee07c498484e3029e056c60e50778d46189483b8bb4a6131a8c3128bc120ef08fc22b9076a60f30940a781f119bd4c1698092b3082e4c0e23a8cf8a603105c23a8bc4a5671a8c440c23f110122969438bb718ea1a8c440c2a110122204452480d901a01ca931c04f03192216955888524c64a1c9598bb70baa1a8c0138a890fc6202c96d92fb17614ace29a85472556119c1b6837f04be221493192872566071c3f1888311494bee13682a0a567061422b8af104da03345f2526398ea17545ea81c70fce210c5ea802723cb115c2004885a5560db41bf825f0a8e060429a804508ce22145ea8c2508ae08fc0c48a94910b4aac01391e508ae174c4528885108610028f2c6a30c4a00fc5bb91e5177607d45e585ed24c5479613585f5009e47940ef52aba5f64aac1b6837f04be060c1ba818525664c0494a8288a6034a1c94992db0306061494a92fea50f4c049438bcea60308ec11f8c70a5ff4bfc136826919354bfe2a3853d0a6a150c5f392fd84d6300a96dc18501994ace1b6837f04be151c29a8cb925662ef2955c36d06fe097c2a38535255632e45de92fb2567119c62e824125b54aae0c1818525f20dd41b6837f04be4aac97e82872566151c29a92ff047e119c96dc45725b54bfe5dd8bb1176e09a411e9292a5fb4acc1b6837f04be151c29a847708ca11dc97f823f25f94bfe23b92fb176e08f497ed2c125b54bee0c1818525f306ec01252f3a22a01ca96dc183030a249c01252c188a6115c5e252b386da0dfc12f8183030a00945e781bb18e208ec46a52ab8306061494ac1bd00493c5e78b887ea527060c0c2891f00494a1e11e8bb6a50b06140c185ed037a0094931c03f008a2ddc5d9841d22d102ee2b183a90175494e0f18351043d4946320864d0b89493e2f184c4a473206441a5223837e06f414351ffa0da01045a651ef835e06c44b951d9895a1424263501185de40428e3c0ab0331466628589fea323126c8d54a7b9332068c4d84a558d82471a097ca7b025e295253dca7b1419458e88a81e0a0830ebc3b548498aa6212494a412f94f626cc0978a0d0352287a81cc56b25252d362b58b4c95270e2c14a8a92a023179c0eb4b458ad62d125b4c35103d2085a147c69905170a3c1b9828a96cb02745afc0f31c412c8e1d3922290e71534912887295270894122412f94f604bc5064a2589421e72511c78d0ff71a245af42df8e120c9a097c2df136629ec5498b590abe0edc09787fb13de2724512838916ae477c5119039164628825b1c71d25b52d5638487828ff704bc4d983b716b2157c16f89ef1392289419f83890932128481c8b55206e288c1d7906d169a1e243b5809d01be1bd43fd49ff81e6131a006c1e3001a0a22097c51305be26cc53d812f076e2d8c1c4833f0ee22d642af89c9032a03cc1b3836b075e05e40b98193144600ec02c8b65208202940488a1b13fe18ec81b8293052a3fdc4ee4b658962131a5b1cb5913dd2d86306873e96bf0f443c2412f86ae04ba5acc55f2065) (ReplayFast.packedGroup 6 0x291484c4b0196022a440d18abca133001c84c8497239f1b442ee85fd0c41454e8a991cf138e0a5c50a51cf852a0a644e851539382454c4f2508ba11619828a9c29b13b542662159098a13b1efc8548faea133001c36890118bba198c2dc862099fb014c8de4c4b830606140124bf7a052077a5ecc48117f52dde0229010948b09640c28183107f06ec84e4117907e11cc5068116907f045c41f8a0d883a10545c8483f822e107441f810716ee2e845c086a704763c1c3f1880b25f611d45bc483f822e041c1bf8375083a2ddc5d086a708ea2de4146826d13ca06140c181bb004a060424d899313be073421dc09f1381045e67e883f020e10ec5228a0d17b206140c181bb004a01141bf837508ea426c5fb87bd230221bc8d9887b211a10a48d68c01009622b464d860b1e2a22342688c01184a312c45680d1026e326c08b82fd213142368d68d1097ef00a403b818f00e604cc5fb804d038e2f82680c5cd0f8933f62398a44941b2914083883f08762f645068cfd18d12f665e48a0d88e62832522c107107e10ec0038a4517922f143588bd8948b151c29a81850306423423180070bca06ec52280251a0218a40e686629a03151c29a908d08c6041c41f8a45087618348a986b11a0210f422a8b5c9a03041c21d883f211a454c3588d00a2a733b467c86a71a014236083883f087642348a98cfca11b041c00286b1211a4a1c63a508d800a10ec634883f211a30763df90791d39291641f8007020e10ec60e81830a6a150c0c28a4519fa31a40dd8025008a131a67ece570fa2012c688848117ed29160038107087620fc5228c1d0d3a454c67e91cf18ea0014943c5ed1ce5473e5228007020e20fc21d8c1d19fa1a746804e978b7e199a680c0291a0221dc43d90792302473c74e8077260e04cc0e38c3c9a0346b474b8cf899fb1a748a980290c521afc301908d0f7e460483c887b190206ec2f285c51d3a43548c685ef19fa1bac68051cf830606140dd8025008a3a7460d508d805201dc0c78073026601340e3908ca2a73c1c72b87d10fce012c026918100ee04cc0e38c4b211b12045f04c1d8d3a2f245eccbd9176e00b460e87bf20f22edc01685cf07fd307603b80730266013460e4bd9830606140dd85e5004a009c0228bb317b201dc9838133183b071c5da4bd98f7e460483c887b231a46b486a8bd717aa17bc2f8862917b22eec375911a948b001c360869d020e20fc21d8183030a29145e48d110bda1f4463481bb004a011486a8c1d10f64604665c14900ed291600386c1141b11d4214810706fe0db41ba837b051a277497f860b21323c5444684e1065207c41a68259141a0a544e4483f907e332c5228ba1020e1a9c5bb8e97172120fe5228ba1020e1a9c21d8b9516ee151c29a8ee71722118c41f4ee7885204ba665c49f025d29160038bad0d7e2ddc08385470a6a11cc5c884630d6220fe22a8a2a899f13848d1443b89e6001c39e87370e6210ec29a8543171a2e945d68ba90bc61bac3b192d5098d10ee083883f099e41e443b91ad148a4354358843a955f013c0394a45820e20fc267907910ee46b442088290c1e10ec7738076907f00bc41f443b88762f1467c818f09022fca21dc47308ea2f540c78c0083a318a488d4107820e32d40e8843b0e7a329a21dc1d1020e32d45228419025e021c083843b0306061401281bb037a086a53cc403025d29160e8843b09e614d42a184c70da7060c0c085350a861b4c081443b83a2041c65a800709e614d42a18731198e1cdc6608ccb0bc61bac3b187070203040426341d1820e32d40e88cb1177a10ec522841d1711291601e8c15082a06248468beb010206040e38c37026a066c52241c78306071a21dc107196a07442e6802719622ef42a381810a6a10ec01f803d22a6317460a8cad08c63a7422a88450f66072486e8ca702de29e40708085155d29e60428a788877041c65a81d10b9a009c6588b89087601cc8d8c7bf20f2009c1ff443b8306013c0268c85186e138c09883230632331c3998ca683a306140c18cb1004a10ec3b38bbd037a3214446847308ea30dc65e8beb00aa07428a9c437025d445e0c1818522a510ee0838cb5000e0dfc0c1836d030a00940dd81bd0b6e170412c8c850be232b45de85470a6a118c20a8e730d3a198a083c183030a10ec0838024a0ef1d8c262410783760db41bf82590b8210ec3b380070bba041c30f8663085643d281dc6d10c41041e2ee81068ecf060c0c2876694b716e4333443b887632c452d8b890836009c81d804518ba176c3f291cf196140ee21d92b294b741dc21dc5fd004e001c5de843b007a01145c48c5d14b62c6e21a8cac94b7105c8e98845231e1f1c61b804d00e5119e03991b10f7d10ee60a8027087600fc5c4842f08ce07d464244358bba1b4421a86208877001c2ee8047087618840238007177a1b4465690f508aa317460a836d06f6085465382f105b227c2083c1070c4122962ee88858d7a1882233c04f231e3bfc2d58c3709a2331c09b80d1260e0c2488b811683a317d481d41078d9e332a036c7e100dd001e0038bbd19724aac2a385350a86174c22b846700da090462e8045098e00fc5c48027020e0ff442287c7008a305401f8b89030601dc0998137186e071e2718128820f0dfc1ba837b083a105c65a8cad08e616ac8c784750416))))) (q (q (q (ReplayFast.packedGroup 6 0x20262ab839b0ebd1f0609e8bd88d831b044c781a913411b060d781a113710a86783880905410be622b8af0820f1a8c061c26b22160632042c047010a018c5bc4085808e019c5be8b8900d22e141348375017a0dfc143819b1355011e02380c3010e02140c18181030a009446988d10203067c46740c3800e0dfc1b68101018609640e781cd0c9206ec3b391170b89030e0238183030a1f0402380c3020e0db40c083750d82295411d82f9007a02046078189131e25cc0d381a5029a26844cc928518d10be6083823b1766011c17c80c2976711d406142f9825e0dfc1ba8be5176631a420c8c6d0402426c67482f89767060438c8f29181e30bc0c4819b131d29560c18181030a23544d48991004a067c0408976943700e42ed8bc91f5d1b0636080c306fe0dd450d847301851b0600380470186041c1b6837525b62ec417c826d04d22f545dd86c103fa0fb48a942f9830606040c289931356235c0cf8025010225e2080c007008e030c083837f06da0604080803f007a020412c82f914aa2ecc96d8bb717aa2ec413689791326067c4d54bb783022edc11d89a9189625da5dbc18118ea2f94607826d0312264a5d9c0c3000e0db41bf8047020200fc12c82f914aa0dd450dc475051922764e389a90342264217cc0c3000e286c36086d506f60db40238101007e00f42f182f906fe0964040810706ea0fcc23a909b113a2edc5d98bd717aa2ec4170826d13ad227644e8d2ca13b29ec5094d2d830233b68e48c819352312e0cf89909437001c2f1836d06fe011c080803f04b2030c08385350cca12ac3b58797143530ae20c812e94370dfc1ba909b22a504060c18185020224e62db80248203060c0c281010049227611d8c808203001c061810706fe0db40c08375037606f42e082590cc6295436a828925b64bfc94989071272027c5ed40c3808e030c0de889d020e0dfc0c1836d030a07f40f98259020200940028ccf06da0dec01e8c1b05e24a1a44ec5470a6a011c06181bd08c6041c1bf818306da06040c28a1b040207cc12c889c979341c41fe4a1b808e030c0de82011796105450d8c4a913b009404289c919da4c12080cbc504760012061c37f06ea0614061810105120332080c48101870db41bf889d04b2030c0838007179230ac97f810119d2346c78387e710863a7268dcbfb04d2324a674cc5904d22f92615cbc906ea0dfc143836d113a09640c08c2b123e241c04f90f5127130ae061810717920dd41bf828706da227412c80070a8e14d42318c2b19d22704676c23b082a31b2674c5470a7a3182615cbc906fe0db444e8259008e151c0c181810a6a06142318c2b0049318646f8482985702144e44bc986fe0db444e82590186041c00385470a7a14d45dd8bb10906118c5e488df1bb22f2a5e4c5470a6a118c46f84151795286e042812e9393286c4cd809f13912276023883f830606143e0c1bb007e0092061c0c30b5b0dfc1ba8185019a120414443fb83022434482819f11e5030e6458bc5008e041c1bf818306da0dd40c2828717e609a446b8025007e09640618004822f177435e90e8820343d446f4047820e045c023810119e20fec69186a917321f040c28183037a00940138bcb19e219ec6368045183e115420b81f119ae053c2d643fb820e011c08b8101173233c45e5818503061f040de8025004e001c2a3853508c619ec63686290bca07341fd467b882e22721fdc6630d7e34b2080c7c1008e001c1bf836d0bba040431486bd03ea096487a866282031f040ff80070bba1f043058101082246f40808047175a105c68241ed8836105c6764101830a060c3e081bd004a011c0838007025e10bc41f81010d9e2f6c6748d1b02b601dc3df909d20f234146408455008a0fec6154101820e20fc3e0810117b633a40f687bf21523ebc0fa8c80820320fc097842f0a8e011c29a8463030a060c3e081bd004a009c003854318c22f045e4867b0f7e41e48c68bd70ec6040482b4c61907e04bc21787c1008e041c6308ccf19da19ec3df90a91f5e07d40024c61808e20fc097842f0a8e14d4231818503061f040de8025020e0dfc1b6845518c2344435481f504b231a411d8b0a98c31154013810718c21aa466f867b0f7e41e48e983fb18ea01146124c61800e041c1bf836d03ea0964585866504761d8c630873b18f120fe097842f0a8e011c29a8463000e1f041bf836d171a2e5441f8bad0e762e940fa87632557096433245ad8b5a01da943c2d9138547861ba837b0b56463c19451bd8d9e188241fc6cf17591f063e080470a8e0dfc29e83750a6a0614231883f051203342415099882e322a5ecc04f23c20632522c41719f120fe00385dd06fe060c1b681850c521af4331883f04b122767d7907123a51f060238117020e2f2c5cc8cf119261f04691804f0052115420b80730f7e1ef483c886f07fa169c44e8bd88f83013c014818d0fe6460420b8072808f045c0838473148a2f2c6918b99008e4264649804f031a1fbc8bb87c0a133348c0c18185037a00940228c6d1f5e1f7c8f487c18f8211d45fd47c180964c2a061c23b1381011e0838117148a2e64239847517962fec0468d2304da012c60f80290306061484c8c93037a009402381f10186335c8bb814f0f823d6a84cc08d009617d48de42e98306060402282e902da040a522c37f06da) (ReplayFast.packedGroup 6 0x6040c28b758172095c10d47e9846a02e22e5c66f0b961eb2337c53d06ea0dec2a186f30ec61e0a2e5c6290efa1afc34d40bf808e01ac03480bf0435063e20e8cb4821f17d40c681df04e62faa05fc04700c601a4033804900d6087c0878473017e32f46428beb196a2ef420e90aa817f02fc0c78c0117f647545f3418f831e1ef48c0886f10f60ba4456866f1a450ba664991ad193502fe20e82e9005e2f2c6218c931a36023420d80be85d310745fd410f80d6011c034821f00c6019c0248b75021e0ba45fd842317e50ba60358a0d1796310c6498d1b19e200a40468421017f02fc68487bd05d24c1c60f410f80c6019c03480490b962f2c6218bfb1926346c08745cb809201a403380630062151c29e85cb090500c65f98c3d178a322c0c78029011a09a401845cb803a001c31485e50c061714031806700d2012435887e917ce2f845d885f1005201cc3de918110de21ec8c28615180e172c3758c048fd3019c034818f0f7e1ef483c886f221e3a745dd46c18b3a0d64360418f80ee063c3f44b75808e018c5f58cb5177a32b42118c1d031d24e61f5879c8fd304f45da46df824205ca2f9c45d224d11fe878897280c30604894403f8306061449c4007800e018467a803f085a2e7201fc03f18e200e4003841100c233d42148d0d08fe17cc0ab80748be700fc63880070bb600e420887e488ff018467a804b258100fe003841100c233d423f803f008a2e7461184290856343468f8151107621143e380768bb31044039447f800e018467a847f0856347a23fc00700c233d42ec8b9d086e3434104847e8bb317340dd80070822018467a8183030a00bc21480251a1a01240338c47028a17ca23fc73d19b509f62ec82e108fd043e014818f011a00c605f87bc800f04bc003801100c233d41ba837b021e2e7420e802f0836347c68685fd04c2019c13e8c710bb600c436f8211018a336c1928d350e5e188469d85b50fd100c6003801104c2325c6388067188e018c5ff804906fe0db465c825b04d22dd45e7808d006202fc3ef4b75800e00445ba4be58bee363a13ec00700ce311c0088261192e018c5ff8049040e32e413e8bb384d2050c1808f5b0d8f44540ed410f80ba001e1b6818106f6043c68f86c7179e001c5d9812f083a2e7401e803f041e308c6388cdb05e2062416c89949767018467a847500c233d40c1818508e600945ff81bd192e0dfc1ba8d31052209cc46b49c99386027c4f846c7821e347c363803b173a1e9e20e812e8d8f043c68f806119ea11cc69885ed0b9a060c0c08185016209840128475046a325c0dd8bff18e2014c1398039139111961bf836d0302061405980b70086096a087c10f08ca2e72087c06119ea043c0178bb318462f5463885db0d8e325c0ff8cdb029e3cb43f391811eb64b02363c10f0f4e2ecc6118bd518e232e40308cf5009e1b1c5f2883d10de06349844be58bb600bc748930097af113c05b46c7809e176c017806119ea1efc3de90a910de07240c682e11a6234d42fc86c697ab060c0c28bc98376010c0124bb38f4e0dfc0c1836d030a01045ba92f904b52dd60c0818501611e9e0308cf5005e07ec1038211192e31c466d804f0bb61e9c3ef87e710de210c8918d3b17660ac45ba8c230082449c24c86c09767176c0c08185016201046118b759d2216ac68647a78bb606040c28a891e5a08d461180410161043e0308cf5179e001c23a847317fe34c40468465173a012c0fd810f192d11961bf836d030206141068213008e096c01d80b084c3060c0c281bd00d20092030c4850a6a151c23087a717fe09846388061179e1194893823500762e7420b804b155f176c01c9113151127265fb8a888f4f01845e784850f4e32e4232818500c60a9406647a784c201845e7848506fe0db4149867b84b611962a381810a6a118405b427d8416336a13cc14300ed09860308bcf0086121429a854708c2449a030c09d04c22ffc13e827908ca325c03081ef000d09e613c84171739119613e826117fe02742328d1f00c6081c003446584f22e74014804f183a01ca13ec279173a00a41308b7502f631c413e8d1f0846173c2328c97009e34f40398e571e5d119613c8b9d04fa347c211826117fe0274030800703ee336c0aa8c1d00ed09f66388279173a00a420b867b23a632e442281fb0f8e2abc64b427984c22ffc04e80571766001c13e82791a62325c5ea85f50d4a105473942618f4e2e7424285470a6a0274232837f03060db40c2805d000e11545eb8bc91392009401f826097af1e9c5ce8455082210cc2188d1f1a1a379c74e49c9890a151c29a809d08ca1e9c5ce805d000e06044e48bd58426347a4e4c41513912f264ad8213082a347a3d3c09d0f4e2f24034804697931e9c014841703de063c8ed8c708f4f105c0c79115011a012c64b810f1a621e9c6238029031e1efc3de9079017e09a465c8bc922da347c8e9820718e12f26132802905fa0c041848cdb0012084468f820318e21f4c34e919b1a811e9e64b802900962f240c787bf0f7a41e45ea886f03c20bf43d34bd58b4e46725e4c4230842347c8c78d0c8f4f060c0338a790261043e13985f51e3502fe0da91e910de076c05f810f0f4d1f4e21185f10fa52ede13489de9767061402b80cc95e3068c57146c183021b040c0909c94ab32b467c818d1915)) (q (ReplayFast.packedGroup 6 0x188434e81a123a1030e0188411000e02fc2fe85dd110a151c29e80c30905059e09e8c3c818700c42088007239e02fa018c007017e177401886d10bfa059a018c15104c2119c2d6815104c200c4027804b17cd00c60a88261021e06140c18467004a06ec88b8031017e001c06186bd03760544130810f005e01cc3df87bd20f221bc2e581df089e47d41fe8ce91e61077e0a88261017e001c0dd85cb005e01cc3de886f0bfa043c2ee8181030a02e411a8621155e100c67481df03b617dc17e872518f9172e0c0818518b219bc2e58aae88cf00c405f800702a209840878181030a012436980c304ae02e4227802f08cd1b4e2fe85dd0d7a101431040c38da6030c8e08a548da706040c28c75005a2abc03982350f7e02e483c91fc818706040c286a9018608d405c844f0cde063473787ee8cdf316401687c923e9030e0618aaf18b100c600380bf0a8e14f402390f500c600c488e8c60806305440878047006243d402480bf06fe0dd4130806700c60a1c01780730f7e082c3378bbb176a2ec45d98bc08cdf0dec1ba83250cde30cc5f38455011a23844da8ee9140119be3be866f0da62f823becbef0da711545db466f86ea0dec1988301064a11545004031809209840338063006113b60c0818504ae02c2267c62906da14d4337877d0f5909c60038181030a02cc058844f046a095c62e85db02f70ff48388a88821f043c0bd841b196105ee08780bf000e17f420b8b1a821f05ec0318beb02a2098464280bf000e043c658842f022e32f401790b0821f05ec0338c37028a05441308063190a013c05f85fd000e00bc03a87bf0f7a41e4437918d021e330465e86bd080a03120bdc15104c2321402780bf0bfa001c0c18181030a011c012802f037631742ed817b04e232c426784ed186e051403a87bf20f242a48fa8a890b97113c3f444ed837601ac10b85350a8613b40af84c689db060c29a81290da64762267c0bf000e17f40bd812e84e332141ba837b0b56463c2178cc7065e30dc184895082f717742088417207632b20a8c0bf000e05440bd8417083632b465885fd086905ee00880470082054460a804318ba02fc0bd81ff09da329a0bdc1510022009c05f8007190a07b465e90b102f507b62fe8011008e0dfc1ba827109020a1a0a8c011008e02fc00385470a7a17f40a881d9031e07b421788a50b5a120a0f6c04f0bfa010c0208027000e07b42678c0f00e62abc3df87bd046a41e443791f5031a113c46f8c24899f07b40278043004e001c03987bf0f7a41e4437818d099e3a441fe8c691a22113c557823511bd133e02180070b4e176c0ef8c7504ca09c600b85dd06da14d431486bd0b8a1a6c2e5865f015a19820a8c0bf02a209c426747b380824aca267c5430a6a004402382e98082131a138c42f025d063e2fe85dd0da2059e215862082a302fc2fe80070836054484c8435191d054605f8011082217f402380430082009c00385dd2076105c0f68c1b000a463c0ff85db187a333c98387e11e5902fe0a8841d02a202fc003818f00d606040c2841719e211740b3826116e9059e20d8d09082e33c4017841106fe0dd4008804108e6307c691847517f60a34025816700de2f643de8c932366182c78a87eb111a134417e91751885059e0998137038e310a0a8c15102ce324c02780bf196a00bc0038181030a0ba4008806304e22fec0398c6d0f7e1ef412b907910de02e48d0844f22dd0ba60a880bf030606141748bc918d90ba605f816702a2324c027802f00e61efc83c8181155e47d4151c23517ad059e0a880bf04c201040218c1f18da176c79a82a319ae01346218afd0266059c03b8d090f7e41e474842a382a202fc130804318da176c8db42718bb600bc0c0818500e62abc3df823520f2230405c4151805e054405f8007099e09c4008804900c617cc65682e9191509c6267815104e211cc645804f054611cc24082e997e64bcc4564271899e17340a880bf00d609c465682e90086086a174c5f3000d09c62d692ff04e2012c03987bd230221bc43d90d905d109c65f38271009e22d2267c0bf04c201042e681510f8a133c60a8c1b235a11cc61244cf8b9a1f9466542a388e632b2138c5470a7a14d42a193031805054605f802f173a0044020804302a209c435887d3090217343e291ad21aa31d461285ef1e6a352466f831b228609942678841108a202c3e387b3054601dc0e483d502664292267d1ad231a20ec6a284cf21191f4e35880430082001c0c08b7321c6113c05b8235177a1efc8c090a910f621fc8d690d50bde46343e94bbd80e601dc025814917bd2dce42290790f8e21dc039807721aa012c02681330bde2f84603832322e51f4e63a8c7d18f218a437585e3223509c65ce85cd017e010460a8149236201da0bdc5ad17d5054605f8b9d00820044017817b00e601dc027804d0266304461981c702a2323a0bdc0bf173a010c00b802f013a460443d8bbd04e2013c0bd4271a30221ec3df9079000e321417486b10c52180c8c690d5193a17bc2f18ca10dd617120bdc5cf0f7e42a40e4887f0722460443d87bd10de05ec69c87d321b22dcc352822504e237325decc5d18b2173435885f10c292e760178261173a113c5de8bc500e61efc83c90e2978b060c0c28049009e00940dd8c58977b09840359282973b098405f806b000e) (q (ReplayFast.packedGroup 6 0x96a327c11d0c9d336e90b83ee98b30eec62c46058c0a1a6a66bc5830f0a1e0c3468bb0999f1e5405d4ccb84321b3c1fa4be18c862f842e24cc7817e096265ec8b120361eca0eac3a503a932e630c85c4996b17ec3c3426f85fe09ba658c03b011107560ea85df05e5329e2fd87209943184c35c4c9d87864922137c3bb060609bc8864c9b9f4a3b2c0a18dc4992f3ee47d98c938c02465c3904c8f878e0fc2645c3cb07e13216158901698fb3e047be869f1efd31d6054825898e3042418747758e1e1dd2636c38f0eb931a638e878698cb1c243e44c618ac61dba62cc70f255d311e24f843c987b10340124c338c261d1a612c6f50e8130462b183a91821308e38487cc983f0aec3e24c018d0e300260ec5832321306e3288c6498231c0c3b74c078b061a1c1384c0580ae017c0b846ef8d121bba601c57f23210c1e183827497af18dc1128242815f02bc5eb4c018b061e125ffc50b095a45925fbc0cb23e52fce144881524bd2fbe0e182f097d703e41784be78dea2f3a07dc0ff05e103ae07580fb00491bbe0c08583088615a43774ba98c3e0ab45d44acb876a0edc5654bc981f20bda2ebc3cf0bad29fe1bc836b06fe2f2252bca7f0226295a5a8c37906d60bca56dc1e5052129b65368b5102162b6a584c63716112f86224863085870b0c0124bdf8ac22dec2624bd78ad206625e7c0f917652ec638d8bb0888f15842304445888a111c1194bcb8c0e1c92377c7512186152430386ef09ce1c925e2d00b178a44c25e4d0511dbe0e125e2c04101692f06898900b008245225dec3d121112eee2da85b10e492ede81481c8976b160c3c04bb38a2a132a34ac6950b892ec638b85c49753078c043821e974b17145d0c4af09892e76043843c971308ac8bd49ff8a2a27fa5c2c49721b52e061d580af04bd2df63fe8a9291c30e9c4704b7b8a7e1182371c63525ad1a0e15686810dc519fe33f86830b891a162bf84828d031a0434285c496f30f0c9194b75877e49625b9c63725192da61c8928e96c70f0c9384b3b879e2d8a58dc07b16d12bf6256919895470e9470f474d80a64682313c74d0c4d1f9615287e48f9315dc3e447b3877e1eca3bcc57b0ef117ce2bd85f294ab00e48fa41c780ce071a522c3a31675283620d91ae91c3159490948df8aba499a460c38f206d22d682290ea915b3e8c39587330e623e82130c5e504c122961d18aa2910b15ac820483f80d23c523f4c3cb111e460c3c147e587a21a540f390648fc344c48ff80b48fa703f40cc47c9878a1dda3e2c3a901f21c0c17a47bd83c645523d9c57323751df62be83cf0f051de6221849909051b4e2ad84a70b351b0630384e7081d19be1d592648cb71e9484045f38ab612642cd4307a0361de43ba8525060e208a2d6c3a7032914d614c90fa89db1e5483e4405879a3fda1bdc3b90ce20a6452643138a3a146c1dc870d217a1dda188c37906d2072c12d42e985120a34048923484e309c424142a38cba3192138c06322990986021825703ad07b6189835f0621077e02790d8831f15842218e9e82f70164069815d0259045e2708722810b16643cd403f833e069c4d0403188e60a42013c0070a8e0dfc0c1853d06ea06140188027007e2e245ca827116f2045c5c880850826077c5c2828704d2063c0bd8937004a1b4c241417b806200fc042800704e2077c5c48b79170a09a408b818f080a0dd41bf8287030606140bd418f8a8e14f40f68482810b009c018803f172a045c5c88b99083e2e241388b79010a09846ec8b84810b1ecc0424117804e00c401f8117006200fc0038027172a09c45bc8b8500a62e145c4847317420a8c0c78b988547173420c88b484e3018c2d681df807e00c40138117810a14d42a182e904c101fe1ac8216807f09c40c1818500fe4a5403f85ad00fe011c138800709da00fc20881df030a0dfc0c18375050e045c674817b91ae009208bc03f082209c403f8117008d01fe03f803f807e0174023403f84e200fc02e8766822f06140c080b1046a449c227810e807f001c13884ed0be6009c29e8535007e017404482610d820862087c5db02f500fe1389127000e06140c080b10cb60dea013c007004e09c402e843104c200fc3b38047107e043c3108116823310540974117811205bc10c40278062001c0c080851712045c2088429085e2e445cc86b10b9a19bc13080270082010c5bd8b8102322e942f182a310ee46b430a8ba10bde18a488d86eb17510a8e83c90a921c60a8c0a8466f885e2e642e68b8908522e443588411170a17c46ec90d516f221d4437848100c62e142f884111712060c5d088b504d601540ee84031e322df22e5c3290fd5045e0978031010a001c5c48181022e2e64506845d0be602dc0138043046a11cc23a8b8110fe2e845bc87e30d4e09b47384117810a17742fe811706f7043c31041178bfa021400881170082010c21a85ab17522e045bd918f16fa151c1b6853d06f6120c2d681ff171a47841788467860a0b644f54271802200ec023417b807205ea0efcc5d007209c208cd18d05c204620a8c0390bb62a22087c181030a02c405fc655016500c60a88261006202fc027804b213211d45f340c380c616b205fc0310822001c0a88261017e17f408785dd06fe060c0c08375030a030c23a8063090242645228025051209ac2fa890f120e) (ReplayFast.packedGroup 6 0x3a5e2da8e96a2df0d5c07c916ea24f06ec89351f391c229ea8f7c2c1079e0c928f4c5b70b82199a52dc5b114b543be470878f14f512fe25f90eea24f06f410b4af1a24e2bc45535127835206bc5454717879e1c5c89351e188ca011a76ec16902c63b728edc9b5013e263a8ecd1ef133206b44bf44e789ce09fa53dca7b23ab06bc0d4898ea36b11ac74f42c3874e060482882c307093d5613682691ea946c61398f80a28726a414a89aaa11b37c41208ef0a1134a444de5023a046069c0d889b0a04725d40d4897e9a5b14043a24c8b867625f2577c33d13f9212631d8399109120e62448d0c8f5b0ee441c92488ddb1eb494c44cf8c8a195c2b384430b06120c30185c5099e1bb488191b495630ee41db8aee94bb2ac417248279d3a2132412cac1033e29723d6d0890fed16964dc89a1033e261a28fcb6f057a45d440b43ef8a3e160c44786930d1a42044fa8a3913c6322c5028337137205fc6458a05077627d415e88e707961e0c384888f0cd61d442d2818107421eb451d8749072a1be41f78359130e2dbc40b88b322ea1ebc87589cf044618cc158914287df28ec4fa86f907de3edc15891592046273a2d2c9b911ce1c244d085a5139e34b414b8225072605fc1dd82bd0e92209c412881903360c3a696ca3b07464232645c8e713ea0f2c3c1834d1762322c4d091b10b4a26e41c989cf0782089414b8a4514761d2437c855710a218dc81188b91a5a1ff411c8bd6a0471be431b8fb70bc63ec228fc51f069a0d64811513796c6416c3715023947a27d45028987077e1c3c4dc87c9226e2dba28fc51f07e9323e82d875e8a3f0ac41558a3d13ea273c4f18391078608944dc817f0aee147c1a692cd1409147e51e89b902fe0ac44e782ab13c608941e18a3913ea0e443a5851f140a0af441688cb18b1147e14982b1055627d44dc851f0746323a28fca3d13c60f0c51c8671139e28ec31b90230a3e4ba2536c2bd22e91c963928a6c8f5b15ac3d650698bba41a28e9c3cb1565473e309812ea393179c3834afd8aca2bf2645c3a119154706221849708c10b2e1a68353059542be8b285c498eb015c857808894af17940eb472783ae179423047258e4a295a04bc3cb0ea247042c1888f0f06025c3934191839a31d2077c0a901de06428e0c01f003603328dec58308e6223a8ddc219042e021c31051b785b60b6473e51b58f060d9c3b551b381960a2a8d8c17d02fe2a32845d08b2521465e2b480ef232d0a0608d8280a35f20e43d95035a06a43ea822d2010e894106089904495670d4c5595023a0462c447d840af875602ba5b5c3ab16d51f4e2b283ab01521f4a11cc39104720b6c16790408eb718dc3ad51a184e63d1a8cec38905c9466e082886aa33318dc46051978156064a8c8c253057146362298b5c896712cc2a451898aca3a7a881c6072205460e1ac92a2a2eb08941c887aea2e7154c426475b8df21d6a638c65517012dbe15e833518e12db6224866296d703cc0574b0f878e0d341f842d58ff21ebc16a82428a3f18dc1cc88b3161e147c3af4b11a0d218a485e4b0f844a0e643a487f90f5e0b3c5eb4b0996122db4588863916dd2c26587863516112c3e5b58b0e85470eb415140ad839a02b28b7c515201132e630d8cb8a2db096431485e50cbd4596010801d019916961cf85a4a2b70cd418751558776456a8a1d051070a096c37881cf0b8944a62c185c517621a4c3c340ad815a0962845d05b24d52d1e5a3908b16692d1e19f8337168d449e1638326a23b0af4171511b854a078c88bc3cd20c944562168088a22712dc379510d8ea60b241c2510b803e005405950f58ac641ea878c79b24752e7628a8b9ca1d31d3c2b184ad04fd436e1ca86e2a1b306ec0de8218a0e30d8c15d9070a17b16c434d50ab821a4112852c6130e81427615583c924f131a61e78c688df70f1c1a683ee8def1bdc37d85aea13317f42e2508d8ac61eb27fbc6f51fed422e19d8b2ea113406c5b147bd85120d441bc87bc85030b143de40978502025a83ecf6d20763da2451c8b70682228a838c32703b209d2822c3bf0e2a44e43d95041905a22f43ad503b8bc6422a81bc58302421c748c450238ce23eca7fbc1c305c53ee682d92489f5f178412e4fa3824215fc8c44fa1895a1c242784f35857a230c462881110321ed4172830f02761d0a798c5b10e0d3cbe2ab8f2da43649aa78dc5df0e0d3c66010801701651a563c5908089db0f2415784ec8d1f1a3c34a4f158e1e481a774c019002202d276fd09720152dae31d8b6a9d3b147426b4aed845a02948f54725821a042457645bf8b7e16e43924e918c6e34b2739c5e30cc122ae40e88aa9ce318243924e6f845a4b1272bc1e30431387e0df81bd0511379e2248e9e9bb3457c3ad4dcd8b021e1a6c7cf691dda09046f64d49a2be091a6a2c5e50cc11a5e0f3828a8d231a4434b85c4970b110c5c24ce988962f12317cce91109025e04b862e9a831c4c8da4d3d895a133269dc6711a6534e608690bc9a6b416c64e4d318b061a1c221849b04e134b61cc82450ec3457c3b04445888a0e12183c3c310060c1a678c3cb19e1348e1e5878f25c5347e3ca83f09a3719c41e1902316c509de33882769a23110c2234d0d8c261aea67cc6070e4133d62a08533098d33c63c78c00996b17e465a4ce985da2d3266fc227054a)))) (q (q (ReplayFast.packedGroup 6 0x32541048cd900021044102838106ee0df43e58d2b064e0c0c0a983ff0ba30a1c0bdccb719b20dbc1bb817a87ff054c10681f3192a082466c800108221f2c695830306fa0ddc1938205196e0e041b78481051205ee1f683db162d054e102820d196e07cc64a803784d605ea000c209040a07cc106837706fa00dc437800119b2325465b83ff188a17448fd84311a560c9c0a992da8ba30004106803710de082466c81f3192a081465b83ff188a1d4c3a885d117fa09a4029874d03b6448c2f582fd1e2634aa2e8c20d03e608141048001196e00dc4378cd9192a1d542a283830a7614cc0dd84811a4a17d413581dd0ba20c0c8818d2a8ba314cc2a08b1c87ff0154180818d03b605ee5308d24800300dc4378209040a07cc1ff930d10ee41e4000817b0be2443c2e880551e56063468045d198762f8c5358c530eaa15141c1853b0a6606ec88185e50bce312462785d108ea30fa535c30303ba09ac2408c4c82f700040f98c35041232241be8377064a14ec2a0817b0c0e328c6048c9109e2134c1828a6b010e2d2a604c431025d05ee3aa8753037617142f3930a800307cc102820907fe4c3443b9079000217ac2f8817a80030814104803707fe21bc3a987510002304c88781e105fa30243038f1389de1ca2604c03710de06341048c091a032fc42408ce0981300dc437818d224630242408d4a982707cc1048c89040a0ffc986887720f23404982417b86fa0ddc0f982091a020c9c3aa87530a6615040dd85c50bce327c8358c1302f6138c2624d018eaa15141c1853b0a6606ec3e59103085a17942f38c8d1932174464f4001800207cc102820907fe34049864c178dea18cc3ac4b1989c63c4a43ac73319910ffe655873319921cf48fd8cb2806f0824102820d107a21d465b8cab0e72330c39e8cb30b9a0ffc2618037182d21d643a8209040a07cc9868b188ba3174422983f8963308343aa8545070614ec299854103762c64695910323f62c762f384c4963308340f98205041233643aa875306ee0df40dd8709064e054c2e285e70e5e349a530c26909022ff20a9cc9506060e041bb8603051234941358b19080e021c2188b1d14c2342c2698153188a05ec610530d8eaa0e041bb8751261a32242f891ad21aa338434e86b10c061a6c84d8cd0a61b1d542a28753070614ec29981bb261a440c2e28603235a1ccc6a5530d8bca179c98485f126171ce464f53098d924c1e39c8d36a60b1ccc65153038e7a1cc467353018e66345a69cc3a31a714abe11e8a88a52708f46f252878b2616a2941d283147e18ec51552838c7218dc51642e785ce0352901c56124061332856c443215907162ed81c4a49f00e416b523d9b5205046be51d5918622cc40451a58742065a855c53f0a62131280fc5610989336e1cf8cda9fd70e7494983f0916b0e2414d8637116934e63cb876a99af1564283901e98db493c32f875523492e9615e90aa973b0e8c3cb83f28fd3127486f434b85820d2c91e4651a1f231b2267c2b1073e0c7225cc29b07b9025e53d855111a24a1c941854b07464be404b89a70f164bac3b586ff0b061fa204bc551012e1c3c4cb870909723e8c01f40978aa2133c2a884b9095a4a1c94185871346025c2a588c50f6a125c4cd84ff0c261cfc01f86f50a1613122c3c3a30f2a306a25cc551133e1c342678551250e12e44c89283012e126c4d184971336184c38684f70746161c28d854b118a231c3da87b70e7e1d1437a83310ede18cc5bc86bb13260a4c7f544b98aa24a0c04b849b1346125c4cd86130e1a13dc94384b90dea1cfc44f901b099f1f244c740978aa24a1c941854b012e264432e9288812f15442a59283250e47544cc83a325f2161c3a788d10a3a146c2c28235260218cc32889a3255e063c5d2899f09ee2e744d3878b0796335c05d84cf2102025a5cec74f0c6619444d192af031e0e8c5bc8993133e4c0c5ce870d12e642744cb8d390f654c0e4cd86131f76415428c52af9a0a009c3c589a705562de44c94ba5a5064a1c3a7818f250608d42a590e1255e3bfc2a5855125064a1c2c391d513324c044cf84f7174a145401f4ba58c8a0e8c97c88d11f8a1e2c3b189a70e1a3f0c2fd8ba4a6034a0c2a59288a5ff0ccc1ee46198c321b9297dc33f0f5945ee322917aa5f3195c380876ea5e70f1492452e98e96089489d8b62a2270f140ce4e6f8e1a136a4ffc56513fd2ea61a88ba885030d4414040c9819239ba7ffc2c92225097e1bf80270c660db412f4aff87322bfa70fc5771ffd0ba670f82e8a59b0efc9664fa7874a3e9a96fc06725bd44360c1910ca5b7138c95952d7882a36fa8d8cf551c6239341358e389eab3d548d88f40a5ab0e643ae52c58ade15c44df43d387a60e12960c53b0a8a120a959c067081d4abe00c801101614a5630585c497c3112c342463191c200fa118c2310c6108ae2e2822b17c10ea61d4876ea4ff15bc93f529386e20d9c179401f803e005405a5271837649c2947c56b0edd4a361ce8feaa50f153c2a889a4807f161401f5285896204c2941c5510a9a2672075c0eb201548d61359234a4e306fc12d52678c66009a932c23d047637e2844d0891351497e2b5906d01221f8292cc5df0bc20bca91ac5f523a148ce3898ec8807f00fc4ba9213835a263a01fc03f034625ca8fec7b50e8947d64df81a71319) (ReplayFast.packedGroup 6 0x342a103c2791876013410391ad08e6338213cc739189e09e48c0887b235a11cc6a3414f829e0636679867919a1053e2998541111a131203bc7b119c61cdc66a40378376000c01b85e70fe100de24a800303e207bc0fa80010376169c0a787f10b8e073c01b80770d56185443b90790b9101de622802f08a60134440403780d2203440f818d006e336460c86ab22d100de43a86af14c2215442987c710f601dc364803690eb21d465b4a6188a6124a40fc48500d220342a286330a661184319848506de14ec1bb85330e9e0fb42ce81792016451c37491d9161120362998541098a138c0b091508b9300bc734414f8b92169c24a800303e207bc40685e519ba32ec984814f10ed203600181bb0fe31d543a992948b93000c0fa87550ea606ec690860b0fe1169e24a800303de07d43aa8753037617ac2d385c90fe234822e4c00303ea07bc0f884950bd606ec2d387550ea617243f8c5e50b8917269838cdc8b4f169c35786ab196d169e2d3802f08a6398224ac00303e207d400087550ea606ec5cd8b8f0c1617142f385c8868b0fb48a34207805e20320c6c4e50055053e83c820680571d4c3a886090e3d000e0158003031a0d14648814f193e0bac3958ca285d71d4c3a882ea868b1d542a283830a7614cc0dd87311946440c2f38737193d0bbe3a9875119f1082e3a88116831b00040c6800304162e9c39b8b970ea61d443958bab05d7181c270871e8417053c01542078b9a10748d4418d800610740c641d399f612045fa418d800617348dc414f8ea61d3c17591c88007053c015820b00022e6c64a804f040632dc0018cf303a606342408d24831b1d3c3a885f504d6063435491d10fde0f5441484950b0a1e7c69741d38056082c1018cb700022e6c64a814f000633cc3aa83810ea60ddc299874f03760a1c5fe92c104d2180c2e285e50bce074c69092891a4e114c59586f91629000e027847308ea34945fe85f5031a1fcc67e91810005053e015820b00022e6c64a804f040632dc0178417083633cc68584731a4a09ac0c687ef0fe645dc8c0847517fa3d6c0998ea3188a019c27191510292308201bc14f184100ae5308037040e00ac3aa87530ea206ec17785c50bce349c1a284ef0e3d0d163978d2a85df181c01b8a61192a000410f8a6b040e0ddc1be83271a560c0c8e587f1103e0bbc15b8d2f0dc2451c67987351a16144c288841714d10bbe3a9874f0ea21cbc6978d270f3a472417783d5059a30840a7834494c306ec5304a69a1fe29a419d8a6e94d700dc00081bb173629862f0824c8e67139438f424d8eaa1d4c84c4037840e00ac39980010e7a2e5c271824d0ea61d4401b4733840e00ac3a9874f0ea21cf4399873914d647241778cf50b9a10748d488450f8e29846518c29009e053c33a4a6b8ea61d4468a8d5114c3139401b47b18e7a1ce468a46798e7233fa2e4c739174d09363998baa840f1d543a981bb040e33642f09098840f32240158001171e081c67385f70c1a107410f824d0c0633842e490d50d3a1a7c5308cdc8b931074017804f101909363aa8753037617140e985c8840f1d4c3a884ef006f181c38f402b80021d4c1bb875106fa0c943d88207006e2e3c6448cd91876013c2f8802b19ce1074126887b230219d430381450e52138466a424d8ea61d4486a869d14c241745358cdc8057000401b8b8f1912013c61d87b1040e33648c287f32302093420e872b19c62ddc60c802b0cf117263a9874f0e564724671424d8f62081c01b8cd9191230ec8c287ed20f200045c7824f049a33742e48bc294d71a7c67045c98052172454a40378f62081c01b8a6b15523254622804f2396050c3f99181005e01ba572c47517f92aa6399803694c31d543a78a6094d7081c0008733173529861278d44806f1ec4103837d06ee0c9400087530ea200dc67c8baa806f1d542a28753070614ec2998751037600dc64a8c35194601340a1860722061ca42f384e1193e19d46488a6b0f7d00de02780370c0e34ac6298e2902861fcc8c08675883a19d201bc04f0eaa1d4c3a881bb0b8a179c53080370e5213843a9853b0ea2150439084f094c329843a98751188a34ac69381430e5200bc03a84e10f7e342c535d079141929863a98751083a34ac394841b09c2342a3d8c001043e17f40dd8001043e17843aa87530b8907ce1b783770e9e1d441f6879c82f71d4c3a88ca680031d4c1bb875106fa07cc104817b064a33e4000441f8832105467740378e723542000c1f3041205ec01b80010822081429d854100ba298427890d306fa0ddc192836f07da107c23a8419192232cc66a8d1718822fe41ed83030f61107e1b7837707da0e041bb828906fa0c94535841f192232cc66a8d171a260f6c181826b162d298601b800104122984546c41514d7340c3998cd094c300dc0008209040a0ddc02e836f07da14cc20887192016293c2cc83fe949f29ec4dc8a13034226822e8d1d9149e17440d2819f1551174657281ab15190ffe67587331aad05ee0008411041207cc1bb837d0f960c9c58c817a82a74c0c0a9417b8412000420887cb006e054c000841104121f2c981803682a74c0466a4037840a083465b81f3192a08240a98037192a3364622830106fa0ddc192838107fe1204144817a87ff325466c8c4506020df41bb8325070217420a9c20d03e6)) (q (ReplayFast.packedGroup 6 0x2d3c3f6870b10e109e610887530e9e0d2478d827880eb000462f802d009e32cc29d854109e230e40bd814505fa458c03a42a180020e041bb82eb231e085410882890542321c62f8cc9187210d45c542a186fa0ddc8c7832f05420ffc64691b9170d0ffe26983ff1a962eac01687c089a7463c61f91b916fd0ffe0d983ff174610d60168be487ff17dc02a830903c247c43a8826b12662c84126870b0b8e186c2d7866d163d0a861be8377065e000463b800518b631fc618826b0d520c244998b1f040f186c1264107847a041a0f4c00118ee08f4699408d8bba1b3c3cd86610cbe096422e859c80a304bc1038d1d03d2000464184351a5e107420a8baf1a0e01740b784731a9e32c45ee80510c1632941078ccd0d4e09ac150405180ba081c68e81e902de32c45ee83ff1aae0004641803903664b6c23a8c571816014438c8c2d01a202343d587ed230a07f465244358002320c01c82071a3a07a42fe918f18ae134c5d784171a0e11d421a82111816350c6668a690fce460409e8f5a89a708540f4420787fe355c29d837706fa1504279820718ae13c4269883f194a0cbc1848b4b0832106c6978f8b175d081e1ff8d5703d21cc46978207083608545d7420780ce0ffc6ab87311a5e3bfc2fe84f303d21d543a9853b0a6618242e284e50422166c2f98ccd08e612841038d4f12be1a8c6a146098bbe1cb46a944e58ea225844ae870f0a02254409088fa87ff04bc1758d1d07fe106c5d743ff83d230241758c2b1a3907a60f48ceb07fe05ec6ab872f0e6a354c7738d1c87ff33ac000875306de1d3c3a8837d1a5e182439c83ff1a3a354c39085b11e1d07a68e4883f03d234bc30483ff09c234720f4d1c9037a1fc430581e919d6000464184e5175e00b41bb837d0bbe354c16b87e71086283468e85ab25b60ca28e4c37706fa0c9c3e5832483d30ddc1be91c903d2019c19241e983d2472603491c905de355a8e4c06719d6000464184e5175e00b4652804922461fcc8c08c570bcf050c03744e580ba13942f391c904021cce3a983770ea20df419383250bf61cca773c0010ea60dbc3a7837d1dcd47262f384e500020dbc3a9874f06fa4724773cee71e3547260bd8d5719d61cbc6a94f0f9dce45622f3c4e523f6179a272c4e5194a08043048d1c89cb13948e4837706fa076419282ef03b2000429d854109e23c3a8e4cd1d19d61f2c39a8d5689cb472c27282131a5d139667584e52391437601e805902ba0222272c001190633ac3a9836f0e9e1d441be91d1185a0bc486e87df10de38a439c8c571aa60ffc272915923b316c438f51d180ba1c628e5c1f91949472639e8d1ca373105c09751a9895a141c2624b0187963732560c37906d60bc2150c23b054129465288b01152e068456051718e9e1d443ce41d18bca07425eacbd5008d2a4600a9170862b05e418a817094a329440d181a91521294654281af1579291e5238a85035a2942523c1a3034e291a8d0c48d17c62d8a8bcc3cf0f0944261e39108a1670d1c85951778ade2d8a832ce3d23423e3a800c3c9054e419271dd1691c753d868008f6104d63e428b4cf4504e63e328a5c39f20a944fe5f19274a21f0adc37d488f8f16223a884c347229543fe1e192e8a18f213427b9224a17b090411d8f74a13318e45bc506b8002001411e8cae9a8b0e046a2505d82de022282cd05b252140a63cc92ba9e270d3c5404ee789860bc2626c39d18993b962e68039053d3a8e8bc83f8991f323c96c4e61910a130c5a642cb85960e126a3c39f24293516000825a9a770a9c5544d3987420fb268bc38f0dc530068778c009a030d1c1f84cfd91c21c1a67cc3a124f1306e38780088fc315ac1d7903918361f8267ac60d0e8d1f8632987e0994f1e5432992ea994708ec0c54c4f81be43220ccc3af033131361a38ee498330e7460c4c498e1a41643e44c35866e2dd2614c38f24d90c461888aa298330b041a382f498270b041a383c70649302610a8d2e97c7431c2c54b778d3634ea595c55b0932437a58ec49d227d2c5e2ae857d0f12166a58ac39f24312c261aa928c95530f248844a95889e1002537c55f0b3d29ae2ea92ae94d308f40a84a61873e49ca50dc23b1bf924e62c08548838b00e40e248819e2a464a0dcd02905ad06de0db81b90f5d21ee3db86b290eb00ec21e46638b6216e43314855809a00b40a1807490a70e8494d481f873218dc2a7875e901b178c3b191588f63115450d46d1890e2bc2364c3f507da0e8c3cd46298c5242f432f46798aba34e2304cceb0e7a34ba2f3c3ff1a5d172e3a787510b931b8449c45a78e561cdc68182eb19dd1696370808486371d4c3a8860906361c8224ac7550ea209ec30240858e9e1d4404242798e5a330a103c7550e9e1b4432f418d8b320632083c04f020d06363a787510db61e6a0a7d00f006d01ce3a787510f3500de01f85a48007408c4c38a13034a26e2000c38106ee0df4000800303ea07bc0f880370822182c41f814f1736105c20d8cf300e6342a0a7c411107e182c1c0837706fa107420c8415172e2e4c039d09b25b613842e540378376000c3f885e703e207bc0fa8037196e32ac39c8cc2806f06ec00187f10bce182c01b849503e207d40a7818d040e000c0fa81f1092a00dc0dd87f10bce182c0a7818d005e349c622804d00e61efc83c8a0d1dce) (q (ReplayFast.packedGroup 6 0x33cc0008c6f19b20dbc29d83770a660df4067815d02ca0bc46108d0b0b3a0b642c487cb1a5607e464a832706062cba067c12f00a201d40428c4519e600046378cd906de0ddc1be84131a1647ec0b58d2b06520bc42338c20810b00046378cd906de0df437084731a4a02140b180cf05e205740fc8c45192a176c01c85f5176e3caa0b1c4731a4a00046378cd90eaa0ddc3a7837d05b60b646938c2102ba07e46228325192a0c042fa8f2b0fda42a40a882351ce6348408a819b15c9045656e863715bd033e2998541019e33641bb837d188a07e41928c95060227aa067c15d098d01d606780510e9e1d442e4816300ea033c02881d3173611d45fe84731a4a0e041bb8751196e0c6414481e1192a045421089e913b20bbc3878d2a822b32dc2fa81151799074e3a7875103a6172465b41d385260c6403581de82c701d4126831b03be04bc02880cf08e60c6c12687530a761d3c2a0805d084a0ffc0e9816302de13c420784150b62108c1aa870688470144067824d0636108a1ffc69d010a0ffa0e9c29307020ddc239828903a5109602880cf05de0d3420a442385260e041bb8473051214cc2a0842507fe074c0b484c883a70174149800107020dbc299874f0ea232c412c9131084610d43ce86d503a633b221ac7991376268c0cf898888470e04149836f000209643a787510f36108c36a81d2884b0174149800107020dbc29980850b3205bc36a91471962096c0e990730847291c4128a96884301741a88cb087ff1a9c20c8d1286370144067824d05260c6618d83810a760ddc2a0883f21361fac18c834d09e216648a3424d819e01d402883ff049a321c18d838106ee10842cc914721360d343f5442199921cc4659424d80020764126821a85d71094097424d849a1d3c3a8812f08421e6c36a8cbb083232cc0b7851902de017417584e31962332461c8bbf22224612210c599083232ca20ac74f0ea228948a343ff80a2172c06742a188ea2fe2126c0010e9e1d442e48c5e819f033c09741e98482272a067c075019e07a465b8cf3041e105c5cd41e9819e07a41078415083a2e4a0f4c415195d07861368be90a8a14ec299854104d24bf20efc2930002086a0e9c00103a6078463941d3847a08ec5e940cf80ea00043a981d3019e31bc67981df046a07a45cd8417155e012c0278bfd192a12040de860b1a4a190c3548a2083d30e04149836f0002096411a8c6f0bb600e454487e7108607a40b781691a163084209882083d300ec88241df80ea033c67981d3052601443a78751025e105c2098b9b1a1605bc0ef81e918ea4b020f4c6bf1621077e1c0837703be0a3491186bf03d20ffa0efc38106ee12048a040cf83a60a4c0288001023200142ed81df19f6033c1498001000a077c67d824d083e10745c9805d02de0a847838cb1178d0a8600080050bb600e43aa874f0fce210c2d38cff0bc62a54333424d8002001401c829307020dbc11a825910fe42a443b91ad083e10745c9803b00ba41720efc001000a1d543a787510d7e09345c9841d084208d43328b111ce6113c1328cff14aa20f443781df0541108620e86bf0002001401c87550e9e1d44087887f089e1f7c314865f10de09942f181df19fe0a8639582a0849b0ffc1bb824d03d2120491143ff80020e042a2836f0a661d3c23192aa83d301741c08377049a07a401d837d0a82024476e8088819f033c8d64279884604ba126c7550ea2180c34d41e983fa0a1a0e9c5330a8a118403a800103d2074c2f4824d04f20ffc2d38cfe87ff09e4356829300021d543a98453082a2d74103895b0dca31ec2e286010e5631fa13cc00107020a4c1b7825b0eaa1d4c6378cf3047a114c3578b0b124e1b9430185c4849b14cc2a2846100020e04149836f04b61d543a985eb0b8a09346378cf3047a114c493424d837a17bc2f88279191a114c4ad41d380ea07a4299854508c200041c0829306de096c12681d30bde17c413c82a108a62c0c11e8c7f0636316a150cd030636323213cc415083e0bac681424d8dea00041c0829306de096c03a83310ea231bc679823d08a61abc5818b0b161a104c37287470cd6227c80d92d9157d074e2e985330a8a1184000838105260dbc12d86ad049a105420e800520d62e4c01c887f0fbe1f8c437888303a6115c5e3917d17ea1d340fe8c8c83a70a4c835863d03fa074c3a68c8c849b1ab42e98001040e00142298ea2840f1ab42e98039047a3c5a0f4c00119ee31cc69086b10bb610540f485ef0be2002418d8c9883d34354067c0cf10ed01d60ff807483c308fc5dc407580a21d541c083770a661d3c3a885410bfa023403a86db031a0314262408d8bfa1204362869b0f3a0aac1434075854200043aa838106de14ec1bb85330e9e1d4410a8211011a0a2412d807503c22e8c6898cfb1a6607a421086af124a081c58341e1800209340f08c6b19222e5c0838d0e849b00040028c8d19ee08f413586a30499078600086a903c22e1c5c18b9f04d608f4126caf3123e081a0f0c0010842078464c8c7304d617d4027906f1c0d078635485450a660784126861b08c246320f0c001124a24dc11e826b18b501d6108821500021d446598c87195e317c65f8b8b197617d40278421005a18942ea90b117da018c77f80750f96332413c81e10e5a1c3c66189610bbe09320f0c1b503c2) (ReplayFast.packedGroup 6 0x1be44b445cf91d61be446c41f38ab607ca2e5c5cb029a055c0ac8d728b97172c6d4814b1aed172e0aa81491d0517262e485cb027a052473145cb8b9235dc09a8d808b9305340ab81411ae116be0aa813d1d71169e1cf8017037e06ec01082b5198e49c22d2c55b20fd14ee2e085b7201e0eac32f927089cb06f40e0904689a7005c01080b105463c6224ac8dd0927068446844678af612742cd446384d61dea21ac1810e9e0ebc82844258b6e170c212874f19f910960c085b7002e06fc00e81c100420b0c1c283af22b1108e49086f91259108647b86f911fd107e49088f301c224121ffc18107fd105647e863711fd0ffe1e383a120a10b1e15e915a83a30f34113828d03020eac1c282c5058e074405180a900490d16344878686531c0c791431b947a1c3c502431986323e743968fac86331cbc39a8fe0860b4a0c4e589d10c6a274a174c0010702351412c86bf05d10bbe00c801101650a8608983370e260ef4818429f81f2335a13dc65d170108be117917a849b0e2497d420b8d32433a103c3c90556405a03ac0750f0507ce2bd84990b4107861d7856b01fa471a0e8c227050e413c0e8825883bf15f43c883cb0f05072634c8bbc831b15f42ae878300ea1e120a9c6f9067e194208ac55f2595033e349868d0b8902361258255070901be025815500dd020e18283011e8901f675983031d4d01de041807d004901d630090d120f5016e02685e680a3014403a805b00ee023409781150b4a033a08ac60d00020ddc1be81150f960c9c58c821c822b0ddc1be832504162a32046c05100ea016c0468076819f014403b859900ea0dbc1bb8344811b0df441f84e106ee182c96d83290fd61d3c3a8811500d2183404680010a6615041108719099902361be883f09c20ddc30592db06521fac0de87f10e9e1d442f1808d019e045615582ad0f39033e1c0837721361b940f9408d86fa20fc27083770c164b6c19487eb0d1609ec0f94077831a02340de805b00ea014400080cf18d633543f881150f7e213c43b81530f96310442a8b9703f232cc8d68d1308e633bc358849300ee114c2f18d0e822b000463580390b9e1d3c83c90a914aa05440e481df0bc6343c11e8e690c7218ec6598cef0dc22d9a067c05b00ea0004067873d18c5033e046818d00b601d402880cf037a1fc439e85c7007204540f086d70dc21b3466e8cd119c2114c2f6829e83c300e408a85c70e9e2d9c24a8ce10bda1cdc86a829f19c621dc2f190a919ba18ec0a841158d3a1254670869f0e6e33742f18ce2819f02340c6805b00ea01443aa875103c232ac0678115040e1a74353860519c1081e65582a1049a338410387d1178509366558001070215141b785330d961afc6688cdd04b6118411e84531605081e670824d0bda1b541038cdc85431d543a88605164a338413685ed0fa22fc48258bc2822b32ac1c0836f06ee14cc3a787512136334435887b1178609343458114849b338496085ed2095033e30680ce83c31cf402d418d80ea016c046818d0dea01da0c6c18d083233520c6c73d083a06340de800118d634542e7841f0fe211cc01c84750bc6344c5fc8d0f0bda1a7c312824d111242a495781e0849b3a840f0c1f91965063620c8b96811b016c306807500020874028805b011a063409786e1083d063603a800100b6183410c411587da437c3d0408d80b601d42998541011a045486e84c6822b06343aa83770e9e0df41928c2b19aa324462083011c521fb483c90a90072054411a8e731a1e39a4677811503360a820c6c00118c61cf4635408d80ea01dc02dc05b031a084c04641df99aa0b6c68a417b82f6077c57b863515f1077e31d8637167905ee59f8afb0c722d0a046c05b00a2063403a808d02f61b740ef8ba70bfa03120efcb970e762e3a0bdcb8f1dce07ec5d3873302f61cbc5d5408d80b601440c686dd00ea1d543a7875103f602348b887331dce1e6c158817b02d6077c6718c9f1aa234dc1818a07141218dc4e241df9dce077c000837d06de0bcc0f08ce705b60554289897a83c300b43978c8917ca463c61d41df8002318c63d872f18fd0236000808d18d6074e20d812e811b04bc02d818d00a201d40fd86dd00021d541c0836f0a760ddc299874f0ea20df42fe80c505e61e743cd808d0556074c2ce8475083634546488d1317f20b6c13989d6831b016c03a80510eaa1d4c0c681f3224e32e20e9ccd508362e3a0c6c05b00a201d41bb836f07da074c028807506ee0dbc1f6874f0ea21e7c0c68c671f15074e29d85330e9e1d443ce91470db616720b5c5dd010b1b3c330405b80ea014404281d300b600041be836f05e232dc66c837707da0f6c4f6405b819e000410c836f06ee0fb402d816b03be04ba02dc03d00b602220e9c00118de3364067821900b60b64610812f06de0ddc1f681d302d6077e6858413082a33ca0e9c00118de0b643118c20819f0004110408580a202140978b9b082e106c0678cf282cb01b416b40cf8b4a342a042c075010a07e466c80cf0f9634ac39a8b191a15033e1bb837d0f960c9a042c00118de01d466c837706fa311404282cd03f2176c01c8325192a01540e487df10de448c1778d2a810b02140008c6f00ea336406782d91842058e01e9104819f021403a81f9188a33641bb837d064a3254180813f14c502160288075010a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c448189170e1e0cf428192d0822315dc38787771186231445987b50e820cf447f88f311de0e6481640cd811e16dc89380850b7a0332070d127011e02142de85b72546033621986208163023c03f83c706ce07040dd891306a60bc407f80f91212067c47c408f80fe0f1c46d808f0eae02c403f83c9078e0f2c2de85b70b861c843838111019a24c419b870f1f6a0f8480340cd822216dc2e1808f0eae033438380b100fe170c1e583c70b7a1c840de870f200e3d841f086c521b10336066808f0eae02c403f83c9078e0f2c2e085bd0b6e170c34d87210e0e03844978941052e25ba070c5c10b6e1d5c33080e1123e24f431b8c1a81c306f43878f60819b023c3ab80b100fe0f1c1e585bd0b6e170c39087071f2206f47a1801d00460c241818eb11eda0d64093408f816201fc1e483c707960ec400e8023019a243448d8911123a244c4878225057a0e4411b812711e20cd4047870f033a203c17280df01c22d34481419d8e96406c40a8823061a1494231408f878e244c19a83cb123a1d2c15e83b10b7a170c390870f198a3acc4118135011d0336066811180fe0f2c47640cd816201fc1e480cd0222247c0ce893e8223033403f83c70762236c3a5817f11b22354467870f0a3d033603f83c711b6170c03f83cb078e16f4390817f0aee09dc1e4801d004203343a583b107aa06f446c88d50e1e0cdc15e91751186205c62c877b061e0c343358111246a38ea13bc07f079224fc11bc5bd0b6e06f40dd8359254646ea0cec3c7079224cc49882bd076223d40848335033a205c833419d878e0f244998335057a0e4440882e501be03845a68906827319ac832826d04d638d2058c6f500fe0f1c1e583b106ce16f42db81bd0376173c33c80b1125e2484486892312521c3c93a88c50ac620643b58b6f0f2a0f848dd88f281631bd42e7807f06ce31842e785c300fe0f2c1e385bd0e4218cc37a8367252e0f2c1e383c90dea19e405883b10b8216f40de879507c21dfc09c894f12b225bc48e894107220af419b829702fe15c41128f6f1e7a3dac654836504e60c243ee819c82731d2c2b7813912aa250c4898933052e2d8c1c8817f044a0b5446141398ade06ec3879275118e201411b833719ca04e211bc1bd1262252c112829722d209da09cc70f07220cdc9668f6f046e3c2a058c96b1232254c49d80b1129102e6288846681630e440bf8577044a4b3203fd01700fe1d3c058894d0ea225c42db85c30e0e0dbc02883ed066214cc2a084cd098a05b4284834d11fe259c5d28956816301fc80b85b70b861d3c38380b106de0fcc3a880b90f361a7416c86f9129e01fc80b85b70b861d3c38380b106de0fcc3a880b90f361a7416c86f907da04e42a7839900a214cc2a0856f05be1be41cc80510a8a14cc1f3863b128a0fee252846087cf1be43af88b12036464c1a6894285bf06f40df86330d7e1d7c14488b1098a24c480d8509193a251a16cc05108221d3c2e081bd037631ec64f8cc3047a34dc8f4816b089e349c2f88ee4827316dc2e1874f0e0e1d442de85d312d60d3439089530e1e354205cc07f06de0fcc05890170b6e01fc3a785450a6617043cc86610172107c24c8460817316dc2e1874f0e0e173c69b40b1a02e16dc2e1807f0e9e1c1c2e0892d0846330c6a980b10f3219844958d370c6a1abc493849919fd02c680b85b70b8601fc3a78707084624b43a8892f1aa6014449089290f36153c2b7861f109a4364458834d2036464c491408586a6436203fc07f037e07041d183fa80ff16dc2e1808500fe0b6446a80b9073a0e841f381390e0e005c0dd802101620b7c3198017003a108420a86370baa08543748089086e132a20ac90b033e246a09cc35905b102e646a82d900fe02142db8017037e00742e181c100420e142a18181008e02e41a982df0e0e10540b78138882b06ec2db85c30e0e060416f801d004610541a68127084210e411e8c0f026a30ba21ccc15026a30da1fdc5e907090b7e00b802302d2040a16cc07f010a18cc2de85b7002e00841f683a105b224b486c82df125618d41fd892685bf0e74490892d0742241486c81bd037e07041fa903d0f1e1b144949049125e0a24458856f123e406c1e192750eee0b7c49142d985b20fb220fc41f12da18e44b2441f8c7618dc4b142d9810a0e741d085c321b23c6c20f40b181620b6220fc0170376008405885cf05b10fee3108439016211a216cc2d9048208fc77c42d99bd208f46f9407f810a0b6420f83f507420e742db80170046170c0dd807f21ca1c1c1fd8423084217b473b823d1cfd17b62f6823d0292364a2f6c1491b490fee0dd8f931e760fec74a441f85b20fca20ac0230302005c08181bb1982309c63c83fb847a107a16cc085037e070416c838505b20fb40c08017003a008c80b807f069a43941fd8127181a23bc47f841511f223dc478878f1e5e240216cc3e7224d02160139051073a0e841c380850b6e005c01185c30376008405888d111b223541ac90e5119e1c1c2e780e11bb639d411d8e7c810b005c01083f501622344475880911761ee42ab88d511b217042db85c3037643640428f1b0bd6173c16c45eb9e0a3da411d8df685b33e2479982d9194501fe0de81bb00fd17a600b801d0042060405880468bcf06fc0e0839f24e2499c1c245d592961be44b645d39292) (ReplayFast.packedGroup 6 0x342007c00f003a003c80685b70b860b543838017082a144c07984ca803b096400bc5b7003a01fc05f85c3011a005c1a98707046a021401185cf1f25008e2db85c30e0e007403f83e10312173c6614017803a01fc1cf9271037a06ec665400f846e003c00e80bf00fe2372007c01d0b6e005c01185c3016601fc2d3800f06b20d4c06681030e0e132c2888036801f02cc00e807f073e06ec0df825b05863c6422e844f08be08d42d385c10b7a16dc0de85c30432085c54090af06de188420886c5021e003a1b7c8e711a6068c46842c3803a06fc0dd91d700fd09be1ba853d0f0907061cc92910c76487a0c4c1810756414207dc6871839020e90792f28043145c3f4401d874e007401088dd07be0f941374021874e020c1498021076e234a010c8e907aa02cc4708020803b0e9c47480830526062400e81c1037602cc07d80b3030223742db85c311b21c1c2e78021067e338c1f9402191b223ac39684930aa6118446a401d874e23a404188eb0312237414985c10b6e005c0df801d00420d9c1b783e30cc2235415c863701660b0c46c83d711b60ecc46043d791b2237447584e511820f5c21285cf1f590f8e0c483ab016506261d3818907d20f8c137c8e9010623ac2e085bd0b6e0aac15888d70cc2235431b800708ce41445bb88ec83130e9c474808311d61d242e085bd0b6e06f42e18733073a0fc40c483c707960f2446d88ed11a642bc46b867102fe3d7c72d8fb304de0e6415888d48e670e9c474808311d617042db82b10cc2235431b85b70b861c1c2e78ffc874f0adc1d382ad11ad0e9e04180b311ba0ed4475838f052616dc2e188d3082a06942af88cf20662364383872d067e154c87d88e310622ffc95c901b11ca4bcc47642d5874e0b52396c8eb11b2173c385c33f1851020e0418b2701060adc20a46e9895a141c27846e1839e337a366c1e523651b2e2b3876e8d8b14348b346bf8e1a492427e90448d1b063c41f427d8af642b2068c0d104f919b623a828a8ccf12bc8564649969a038426188de8c7b153c37c90f9109918b61a086f921721252311c3af251d18261a78722825b00bc20d862c802b0054008812c8c0b037c0c54601a17a37ba29dc5731cdd0fee2b083fa811b02fc29d400180020232194c50b065117ce19a8ba488470a5c21140b98ab202e22f7c6bd20d10d161e883448bdb0f1c85945e98ab246a22f3c56725f117562ef91588ba715dc88942e986e60ba2292c649171109060008c5e8473090411c451f866e3cd2137c27304dd134e3a48afe86bf0d7c83843078e960c1a075c3a701d508ae33f822a892b0e443ad449385364662231c3cf225110de19e8d40886b16f461e442387322f5a1c0c3bd16dd0ba61c08a7e831b160403ac3a307961e2c03a888e8273089c63841018f120632042c29311aa021405fc1010105021604288d5037a06fc1498435017e0d9c1cf83ab249604e205fc01700460a4c05f88d705d248ea05fc0bf04b3237446781a511a502fe1499093037e06ec12c8017004202fc93842e987920ba42114435810a2354149853b016610d446b41998df23f3209cc2371269021604288d482030eb421b4085810a237404281390202118c0cc88e7035e424c4684463a57a08da09cc46311b9040604282930202020c29d80b28203021420a81bd03760a4c05983ab0abe49c480586cf11ba234c0d290d9043605a446740b3892a08dc48a4085837e06ec149839f24e2096408086530caa0a4c319802708ce09940de8017004202cc24988eb11da238c46d855309a64594469846902721af496c88c3116602142e7875889a71e644739275118622cc470884d11b1124e14992c882030e7c14992710c66009c23380830a7623ac46888091162406c96488e9020223b2234c2930272396c1348f5e88cf06fc0e0875107960e12231c29911d110d60de900109022aa21ffc3d107090b561ab82d4831317042de83cb225d058615e90408203316446d4083810623741ff823681070ffc46888d30106068c473408387fe1e5c2698083114a18cc46983a311a21d3c2de81bf0b86070408088ed0312233c97888db0e421c3c6aa8385079245940b088d68313067c469410191a61adc08041618782099447485c10b7a1dc42bb86710d36382c5268e5b031212140cf819b1d26168c46781611dad0ffe474874f0b8216f42e1843508c60ffc1e583c911b623b446b869b0ce2119c47387970e424842233c8d3201a069c467446391ba234c1d781a5032a233a230d00f11c510e619982bd233910de329927088470f2415385e6884314343f44083837e06ec149842101060eb412c4421837e06ec1d1825900fd107e5a6855d110a130c2cf441591a6239c0d488dc87e70ec482843e78942319a1b2d2e70b350c2604f8ff085e3144c8ab42df891204ba16cc51316550b560e081bb17d508de11b81a111a509de2be8a22846f124c481419da2ae15648c34199919e06c4473412789fa1c4c3a1411184e609b479f40e18f122212066c5bd0b6e06f400b801d03760224310821a816315ac0cc408391ba235414d88e880ff01fc1e5808311d9023e1aa8bea8107023c1a980b080fb0334041807d1d55020e18480831e7903367b780831d6502c60dd807f06ce023c0e082f105e61bd405883b1010a183407080ff01f2033430f81111236)) (q (ReplayFast.packedGroup 6 0x4bc43cb8a3714061c8c253870f03e6267c4e68a27016e027c70746c3861204244db81a311a1129e084900d061304244db828d052628d42538a3706121b0c50881a903420edc518899f16b2171480789f31466495c51346c386120ac41464309946a129c51b8109136e27341848a11035206841db8a31133e2d642e286e913e50c2651a810925ca27342538a37021226dc146899f0346155c5188ab5219a1e444f9866b109a22e43db86d914664ae436183088db30a341498637112e1ad424286130b46145c50e44a78212129c84986d913991ba62498a328db3042425389b70db228440d48a3116b227cc1e2828d0526230431d82d9144d1b6625392e50211147e3388b04894f26dc146899f034228442538a330a3e280c93588c31166214443f451f894e28cc08489b7133e0684508828d069e147c1f486d9139a2a044f092dd118622cc82488070fe227ca36cc9b7133e0684508828d0a3e0fa408484a714662144458901b25ba41544f0451f936e267c0d08a11078e129c5198109051a4b8c4f990491162406c15592dd13c1129e08489b7133e068450881a314620a343cc82b524f627344cf828d0db2129c184ca27016e0c22084c9b7130a06940cf81a71422267c51885a5146e147c51a87970dd2042450146e98f2e14e22d2c55f0f22477437481148a3f26dc4c2851f146615dc0d38a31034a28440cf899f1fc6027414685a513e6209443fc2b1139920961ca828d0c6e1bb415589e08b4b26dc4c2819f0b4914e61d08b0e8a3f069c518819f133e06949158a10851b26dc29c851f051a1c9e50881a111a11696470899e8a73147c43f9093110628d428f887f0a7228dc1468a110b8a28cc4db83b716b227cc24989cc8a7326dc51a851f110621fc5ac89f30df20a34508833f077216944e68539111d169628f909310fd14e62bb817f146a147c441887f16b227cc37c828d14220cfc1dc838f139a14e4501926b259a230c46588110f762da41ee4539939a28d428f888310fe2d644f9828d14220ee44698539118218ec4124539939a234c0bf828d142228d428f888310fe2d644f9833f07720a544f08351079a0a040f18539144e134c94882bb11620c9c80d8c648a730d445ac855f232e129c34085a30a721c9c10c8b1b0d9e02ac2d248d38a3e144c441487f851a28444cf81a1136d147e1468a11130a06944db428d91060a343c883f506b2220c146887f11a50a3614692e51106147c51a8797173a0f1c5018a37136e2614084c12b02121c8c913451f851a4b9451b828d136e15dc1e2898511aa27cc1ca86f9119e280c8c9870f0a3d2356470828d9106267c146879707ea26dc0cf835913090a364cf8a37146a155c1cd88d3051a27cc1ce8ad9202a0d545018371136e2ca4935428d936e220c82488b120361f6c79792d9140619ac1e3831d069e0da41b5903d1c3e28cc05e92dd051a2782469c99f130a067c4db48839462220c469488f916a28ca441ca3111064b9444748839106267a469ca11035226da468d00d133d233e1e38cf8917f15ac653488f930a069c4db4889a0b649d2441c1a3136d21fe1d0921490f71234650487791661252438c7912101215611382a504f5214e3cc8852907b03fc8df48259656289a410c4791d3d1fc637a834a898f142c2b084c68edb160c3b647dd81020a0403d80248fa3125c22347c1a08610e2055c0a501560092252c5df0bba188a011c4a500451ec62b283e28f5702440b88c05007600923d2c44b01991e8604e91a48d8b1c3c203c38110321b121fdc18f08861d4c02883fb080e03423c2c56b1a791e0e2b5800e8eff0d0493e476d8f061e1c34387a48eb74a4414a9034801f160c00746d18e1a1b4239cc563001d1cce0668e208e5b11ac25d46e98b1a157c86481810ea2433423684ba8da30d043a146c5918a1f22348c57b0cfd1a3e309873e8d0713ec09746818ab6129c2ce467f8aba1e5c2cf467389762d32337ccb50c4119865ab87891661190e2ad92f48c0315e437444c788863a7c25681850816043c26345e780a215222e7c55f24b517163c692bc8b8718cc37a862282030f4408045c18aba1e722dec6f50ebe18cc5ef45b78a22167a2d3c55b212914f631a88088a3b156426a44e58f22167a26ac5110fd10b5603b885b118a4bca117c39d2241078622183af0bce07840c085630e9e152433382d5045e12c403f823715da10d2006c3cd001901de28e851b0e1a1352011c5150ac203cc4ff8023240a12c425780d1014a01dc30b843c89731ae445f92d888cf0cec19e833714c9118e0318efe88c315743b7445fa4ca180222ec6d1025d10161528404884b0e2c25c44158a9e486c93a43f3875e497a1f2c0250206028c0cb43e3875644c21efc37120a50f5e43d88b8874f09a402981da80eb178c315807e801f003c03a418d801e063203bc00f00ed033e00780ce8203003c08041d1801e0742045c00f011503ae00780ea8457003c1154375801e440a1b7c00f08c50b5600786908587003c3474259801e19fa11bc00f17ed06fe0078bb0837b003c32141bb801e1a020c4c00f0d05043e007908e81a3003c92840cd801e424205fc00f24a902ce007866e811b003c86b4085801e1db203fc00f0b890096007802480ab01543394035941e26740d089b480470fec29f9086803b12a42d14017806a) (q (ReplayFast.packedGroup 6 0x122c4574945929e23d40d3807d1352122c01f8181258a2424439894513790f964c7809f135107ae34283e4819b07ac06649578b021fea4a4c3471291255624588728eb71d6c47949518df249da3d0d0b910991d6e811875b007e063403e88ed12a225dc4c58225073218ec67888f5052e207c45c87fd0f4209124a8c1a7135224244de83990c7633c44a888f492a720e409749518f42122c41787ff253122be45d87a1105d1d6e47988ed0eb647d23f0c225052e22bc40f475b8ade25443ad807d12ee1f8447a495192a247d2417c54d109620bc95a48af91721ff43d088ae92a315bc0d3875b00fa23d44d487e1891642623add02308961e542c2894f007e01843f0875b20d9253e811844b0f2a069c01f91f51212221437a88eb135e0cf478a927491d71e541d1910e889723ac01f807d131647d44ba9023074225dc94888b120364b643e4866b0e1215fc0c084ad0aca112c20184f117822f14028847117c123ae0d3807d12124b144de88eb135122264be888912ed23ae47588728ee715bc5f1877292770f0c3a58a6c8133158c499893b0131185e12c8616831b15ac0c6494b856e233a284ca4325222752225c1810afe1594284900b178a014422584ba8223252c0888e3704d638ba3c2c6350c72297a373c74f126e112c2b1818112761024205808d0f09185e30b86e691ff15ac47f443b8876264a4a6c9a7013e27524a5cf771e9e09a4723491f89162622471d12b123d14de29b88e291d30efc47448e78756239a117c3c7045d199e3a986668043157c0104405844e10124a4c2a7251908e63a4823889a70cfc2694127867a049a4a3c3ad0ca61dba119c3b507720edc5674099813208ca444c88925211e160668784928b15ac1d788ffa0da2f143adc0951265113604f89c684630e3c3ad41d78ade44fa058c44d0461011647f91048087075c0228043016123fe01d88fe926f06048c4425f804e24dc12f49438e1e27624a0c9ad154226f249fc8ad1fb124f61e38d0092771d546f3493985620e7c9644929947e26f496e8a4288d311a48324865878e2092161c39f227a096a056c22710ca02b40f38929046d029e11380ad044e21940f282c3221a029a0e8c2a71a7607ac0e849378c66119249ac10f02f124ce3a785631d3d24c63a88938925f17747d7452d8a5a467a496c58118d124ae2da905e91cf45144724229895a0284882409b8452026a0e5c1cb11cd245610f8915042d073e0e7821a9253443403f49278b623a6a342c183214118ae3158684924b153c2a68a7c9247102c8a649218806014248fc02511ca026a194c563065114be2978b7a923b019c85f491b8396337a48cc71d0655245e2c08344922b178431044498ac61124225808d021e1322489c4790b51240e1c7838d1349029e48180a700490ffe3a8822707fd2446645897e921b0d0c577490b8916283a02fc05f212d119e1d5900a843b1fac10e41259216119c4864123824a048c012490f83960acc809490d86860cfc531490b88ce299c1a08b2c921314044ba490791ca0f8a482c52f1e49240e4818024828b3e9475f81451b61240e89591ea8323089c152819091ff00f405848f791ba188a0c8c3ab0321239605188e48fa7017488a407d8b0a1f4c01b8a4f00fa099e1e5908480fb16143e98a4f073e00dc82a87d300fa068c2c28037149e23dc4d288ff132a0d5413348ff80fa068c3e988f7134a269c1e285710b0a293c01b84cf05620d649518997134649d438782bd066e231440c830d03b223fc5ba860d0c26087c043899a91ff1bd4256850b0ac6131247bc07d03461f4c4d38585149e23dc4ca82b10b0a293c01b8355012e0e7c18e9015132e0dc41b99275118622cc0e58aa3182e404a47bc07d03461f4c4c989a7012e161401b8a4f11ee268c90d92dc91ef0e7c15a831d061f10544cb407d8b0a1f4c527803706b216143e98a4f00fa0f2c841407d8b0a1f4c5278037073e41542c287d3006e293c1ac85850fa6293c01b898f11ee26f403e89ad04cf0ac480b924506e20dcc7d3407d937e23fc4dd89ab22ee231440c867107864b140be8393099e0ac44d7870f259a0af419b830f061a04140ec826700fa24066498f6a91ef26fc2c28a4f006e263c1cf82b111ed23fe1cf8a61056a26fc47b88f9137923de18e89af24ea230c45988f711fb201c1aa90150dea490a47dc66b0e122c0247cc795248923de4d68415135d1f4e47087d291eb26ec0d3898891db26ac0d3897891d7121c53c47d391d623b41d58565228a1f4c864840b07c923ce4c181a7136923c64bd88ef834e26b2476d2e511d70eac0ca902291d31c3c89c927491cf2b047b382f691cb02a401248e3a356125c36048dd8cb2191c03f45bf977616fc1ba431f863e1bc473848d78d16235a46dc05902610c1e3388225060e22c246cc5170b4d235e05982a50d9923562af88d38af6128491f48d18c360ab43ee925281df0eac07748cba2be22ba447c0ab20e91fee3c787fa91070a9c584487f87a23002412c75321691c9e281870b8c261d1236cd1bf03021b64028857b088612ec59546e9888619ac13846d98af6128a361c2b1119d1ade06384b1046d02d643a80b52292447a09cc2a9027116f61a0863c894f0ac466d43098b7a1d72146c6f90e1504264db810906121c9c14682b1061204243618a310d6e) (ReplayFast.packedGroup 6 0x192e28586de84871d841214239844a18dc3a48653059e08e432546538e924b1c1688dd90485186632986188dfb36b40a48e848ca7104c20c841a8c334b5c6d945d180ce04a2081c0110205096609985d08457194c2b18259128e1c0411542598ac61bfc4a3422b8456096430c42458ac6091217dc7a911361bf2074c2c501d20bea3b5c9011edd1c2e3858155027e3612385cdaf027a3aea37dc17f0aee4b3232bc39725c1192e14b8ed28c8b4874463462389f61c2a038c41100e106fe3228657037d010e1d7856b253e010a2dec7a50975091640887af0446091229ac70d240e3272244c7091f4511be1dc91ae86670af4199904088db0d7c411443586664472122c3ad048903d619f842481cf0cfc29a40bf81ce03d40124075930e02fc03a92b7130601d421a898908da156487e8c6708421e5c0978051131618d42ac897512e614f445888b920361edc3e488390e120a4c300802708e111b621a8989131a02142444435930601d463390fd0f2e46fc7f180410b4a157c2108051126e11bc22d846d219e262421a898c80eb40a44c1898900ea188c325898b021225d44b985bd25e5192e03a862313160424470855312ea25ec31fc6f9072a020a311c63f091315644c6898b219a0f2c2be81df0f2218d4335859f0e1213cc2888623025e0e7c309848907e2225419891fc8c7f16944c646238cca02dc3258e08886b25d431f898a80eb260c03a8797010a26344c480bb0cf21bd405c82b1173a0f1c4104075883e19e437f88a50f2e198c05b864b00ea2f6c2bd86790e9e12fc33f43e78aba1e5c2d040bf930e02fc21a83e714e2188c53b86fb021248a453a855308fe294c1e29249118622cc42688e114c91bee084862314ee29c452c8b2714ea294c347c3c5087d188e3c692bd08fd10fe82c9248886b02fc4c3898308fe157c2508b2724b6477c4c584f30aa6263463388e102121c340a9897a862718ec9488b7d117103861da828c817f261c3c2897f130625d41db80bf1312262c23f838f0dc615ec458901b0abe03844c6879d249221a42cf40e1931218d423f87d9071e1b8c45c87b7075602a428e812f091220e433582930df6451411b8bbc817f262405f898d08fe0eac070863308c21bd4189849d025e0dec373810886f74bcc38684fb118a1ed4347431388fe157c1d5900b0986437a070c989017e263423f87d901c2127409783130212102c47343138c264bcc38684fb118a231c3da87b70e8a0f6c41c40e18af6262405f898d0aee1d3c23f855f0756402c3ec80a9014602740c090df09e619a43b5837b12f2089c633810901c245142618313086a188c87687fb11b9038608492f30976230c21f9220817f11fc1d5898902021bec3c490390c66038437a88df09e602fc4be8b57093a1ffc09744898912184c35947ff8c2620e419d906111291e1647f8989130625fc4ba87ff0eae1e1423f83b7118218f2487c671191d23fe4c1898711fe262c4c4897f121e1ffc1dc847f20da157c1d78bc5012a1d3c4bb86391262127409788391122406c9248941926e0422498c47f0302157c3a7906d075e2f1404a857b169a12ec86f490f88fe0ebc4bc810113192426288812e91ff260c23f898b20da23fc04e897512fe15dc4c489770c720e2c37648ff88fe19244c648f1897e1c045b648eb990a0dcc48748258e1e0cdc41282bd245922be2318482915313cc67a4889869a4afa264c559099121a6283810890cf0dac1168bc4904b0e4c966482192ea25ec4c0897d0aee184c61a441f8f2e15ec20f47ff853625da3fdc3cd10491dbe1d686590bbe1dba20dcfbb083636d23b5c48913011bee4bc829912fd192e4b9809f12ed18fe2bb8979226e0e5431ec8e112f5185e3a88821125916f682d853c803f007c47944f989f216f21b0c2b10df50ce60868713058d02361d1856325d61dac325863f0dfe185c04641ed867207b212dc299147d091612d8ff70edd007e811863d003e0d843c1818d003e04242b684f9034e33c4122475b821a042c4d747398b061ce231ec8e106c3069c90942458a9a23d447889bd0916489486d4093868227b200fc1b1003e024a0e8c8e113d9024e0d389b0803f47d401f8361031a04240d384f903a2063408481a7003e41b42b583a1178a024c04e874f09f206044dd89a9091618e441788c911521ffc3d989af045e0914478401fa0da007c7748b4d031a04243ca888509861e5427c812911d63b2c08689ae83a31d3c0c68109117e47fc5a683a10ade15344dd848b0b16219c80d87b322ee26bc4d583c7044e0744342823686c3063408481a709f215bc4de8361211226a445888732036122c3d989bb135e18f44788ad9055e3274476463d856e18f21b0c54d034e26f427c856f06c2162c24589bb056a18f447088f08c7b13e42f989af078e34e4198870d0c790d86433901b0f6626bc43488b310ce406c4a08c9d129226aa122c3910e1a492443683411a5a0d8435382448b7b1c342de444b8f663274562418d91e601862c2844b00c2408c0c6803680c31d6c22588890b0a196c22587fb0b0a01f4030803f074212b42b291a5178a0254498444ba046112c3fd8585074601f403088ff007d22263fd875b00fa408c01f82af09da255c4c591f5119e22223fdc07d0eb625142c081a7204600fc4d487fb031a4a0c48489bb2112)))) (q (q (ReplayFast.packedGroup 6 0x1fea11dc09d115226aa118c3592102415415592a9016a265a110c98f134626942b8882082d726f40d189a482a7054c846823f2525054e78f8a1b1efd03964d681a313290386309848d0e7e23ec35940b5866e0af4110408381c2271c53d808315fa0b8a041c08301c2283c3208a17252222dc3da88bb0c7629ec030858501ca04bc07981951c4214541b3809d105e121424589ed142a1be405a879f1fca3fb474b85e30e0d02d62c186870eda02d43848b6081cb4a4445d863b090e1bba070c0e1035205ac0728061135a0cfc32089bd211208c445888b7117a26ac80d881510261eec3d78153135e131c384871d24fe26fa0a9c33f046226ac37c854d07160ecc15e841501f610d424984d3137e08ec4dd852b0b020d1442487090b12054a3d7c105024226bc1d9841510d6124c4df8709122e26ea3d4c121205d1bbe5b2882e89371f0407d40e5821206a4320816b0a9a29ec07980e500c2388404e89bd135a0c4c37c84f7067e26ac611865082d7020c0d489b481f70ecc97f40e5821229ec04181a9137e40344da83b9087e26f2041c083138e03860d489a8810729ec03087a901c2110c24d80e513da0e448068a170a9e0e0c5af81090df2020c50c8c0702d603ea072c9b101c31ea453d8061035226b480689bd0a9e03948a180e1135503960d4868b055a1b3407280ab05021bbc4d78415137d03968cb92090192039401247a994f61ea450a8641142e1ee43d789da8f731ea44398a150c82285c40f88b1203618dc2a7806113da0e4453d91970ad2060443a87d1032a063c1b3836b02121ee443f828114321ecc4fe47b98f7202aa43ac66b0d32323c50c48738f5226c23e8d1970ad2482489880c901ca0d9c1b580250f7308dc56d47af96ca22a23d4c1a9137601844d68a7b0c8226f440f88b90ffa2d7c04e8b728c83403453d45618a1641320b5c0630ac221fc24d90810f9a08dc303840f21c24a2428a88750c8205aa08dc02501d3046c0744701854222ac3804449895a142c22489328ee725345174701866e1c4c31145ad80c2265227ac4f51041152e69a8aa085a708940be82d28a8f0cdc15e88e8898f0d4497b430f861e2692030c63100c2152c819809688bb121c4da406191c2018453d41af934e06bc50c406180c218c2166c70f0e890186470845d1352131c16685471a4626ec10380610ada232a2a3c45d098e151c9628355073a0adc964901506e226bc4df9193118603e445987a905e9151e22e82cd098e081c03084f7258a26ec3e889a8898f2384263845d137a333c22e89bb06aa291496287c50576263c4df820702fa0e5c87f85ac898f26a422ec1a3034e06a446e877311c223743d785470b0a29443dc81a303522ab42b882cd0e02018426884f722de131c578845d10e51ee60d481a3155a2aac40f88bb109615c43dc858b22de226a46ec6310f5e151c4708d230346268c4d28991040e15c41668061119713dc3e8d16f104204ba3d7c8e114f62384318839d0a8e068c1668355040e16b403083c102fe269c4d289910e9649241cc822511861ebc04182bb2499151e47085470fa229ea43fc183096207023e8ca4506aa18c22a3c8e114f618c42a38b45034615c44d384f725e62324425858b199e268c3dcc48d22de04ba2a3c329021111162a384448f531bd440392d515091c062c2887f0cb5192e0278bb703b5181648f89828a8b31f42a286a30d4e3f522a2cfdf0d5a3f5a284c70925a1091e0899232840b0e7449e41c18ea2160c8f640f1840a3b82030c10923e61ea43e881c1048e0e74227806106aa348c0d1807d0a8a03c497280f90c9626944c8908b132d03c61e0817f134e27540788b23044a02742844545889e01841aa92a2848f113c0308d2306aa15341ce87a900fa333c46589bd137e1d241e1898f02fa0e6c4d49089044a027c12388ba838323740d183c1089e018403e81c125ca268c4c88701134d070603e83c102fe113c0308355073a0f2c52290150526232c2a28991134a22c411287490732208c0e082bb03862faa123c7b90c0a091a46ec44f00c20d5403e88cb1376237452289bd131e14f445c89a90ffa195a46ec9bb09164b144d49099137d091e12392908a13290c2848749048f0e6431d82469197113c97280608fa347cc3e8863103460e0c972899c8fa31f441c189b48fa31f4401f48a9844a0a5c465881e8fa31f440c64247916222e441187fd05762fbc123489b89fe2a92333c09d1709131e3438c0121de160c1378781079e199c5e54383831e0e0c26348698a9e154454748278c6e0e6448747a991da16b456181a903462c4c9728a988b5b23b43d485ac83af121c0eb48218a9e207c24692248f534b943ff45ad91da1ea40d481af0b5a2a1a3d4cac703461ea23ffc9ab0346264a3fdcbe325e51f460c0818e86c30e7c1b047a991c22a6a3c2c5bb1e610e9622187d0839702ec07c83a506ae1e140e544d7821a1c4c26b4701852e1c023d2c71314151e163818c11049e2f223b9c8e1149515164d189a5103e2642222c5450889063e490818e8ec313dc38687728e0315bc338863915c10b8e27b810884430b8c17281c301be088445481788ca7142c49a42d38aae1d241c8809f0ca64a4445888bb10461ee416943bb857a0eec8ba8f028dbf1be43a1889f1142215c45988268ca718ec04f8d492521) (ReplayFast.packedGroup 6 0x8ea142c415119e26ba11dc2cf082a233c4be40a7814e18f2118c757074200ac2c2879b2539082e11080b5015a082c00f82310c6206041a281a7005626fc27c89ac84170b3c142820b0462060411d8344859f00ac8fa4285814e082e318897a814f082c05381090477153c31f8974846323d4118801f034e403c83a823b135108c647a86310eae00ac4bc83df00fa403c18f88f3041644dc1ca897a8443408c056c0b5044202b404187570462220c78980e500560c3c4d342318ffe08c4041807d0212153c015899d134e263c14282cf1346195431f88eb01c90b3e242802b134e020c03e81090ada153c5b1848d1186266c1d288b30a2a0c24319839521ee2f9c0724285931e00ac4d3808300fa04242a782e28463020c1cf807d021200ac4d3898f04620c744cb87b30226231442d84d284630f0c03e81090ada0a4c15a851f220108860568a7a816b117405a8221134a117405a82210462161c3ca801f12e64914041423188ba02d44cc82218462088450b82318e962d3422f88bf0b0e13b43ca80610106010c00f80a7110a25e44bd897702121bd42618e1107860e4411285351e4e346464e82cf2275039e368889f1142406c408928b0eed02d622e80b5134a117405a80e7007e08c44cb808300fa04244c781130a8e072c0724231899e020a073c45d133202d605a80e704434b9421a898a81cf285c05ac45f016a04240c08230816b4b9426880e7201e018405a8221034e25ec4be90ed0a8d08864d689750be626ba05ac3af213a13449728e1101ce403c03088f520da02742b5856f0442123409780b5034e26b44d58285135102d647a848d025e01842b780b512f625e4142c3910dda18cc8e0422180c215bc11089ad135625d44d482850b862de2110c2d505c5039e00f80e7130608844ba445f815a408a22ec02b134e286497291f487f719741d24379869a395a1a2c3fb021108c60c780a68417007c015898c835b0eb487a418d846e1f3434c8344815b424c04140a7831a01f4041402b8056408c0539093005629ea053c083204600ae05681ad00fa0a9c1cf87cd0d32029c800825f00560ffa056c0ad04160184477420b810601844bd40ad835a1a540d680ad0266007c0d3803f0ad226f41d0900b0a9e037c15588cf0efe26ba05ac08312ed02b60d68cf1041608c40c6898b015a039c05a8108841706b467880a7010623d401f898b074215a480580df072a020c4bb881f0df222dc15588cf102625f4105903e84cf0aac1a692a92591082e19b897c814f0e7c1e5820b0d32400429280a6835b1ce40d68267026618c447741ad86f2099c00f81ad034e403c4c7437984ce11746788379003e14041a08aa10df222dc3da8747034e184c4d489ab1366199c454445d84ce10d60d389bc86f304cc47a426786f210d403e810904ce18c4678898b201e039c2a7856d218e25ea21ac03f04cf099c1bcc08319e20de44bc83df8106262c4bb87e111e90de6041803e868b00ac1ef431f8ada15bc54142b38e9e158c8da4285868214d2118d14b010508ae1c792688443153417141d7805a192a07dc4fd09ad0266159822a811b0dfc04c402b8056023207bc38901f5039e302807481c30e2407340ad924a01d200fc133003d029e15280ac812f0a14053408d86f20c7a041c08d01064b9404b40b58ada431a04bc3451351023605a81a301c202d40418061012e0234678854f0eae145497280e5134e0c3c31f834f021204840438176811b020c972816b01c2025c0418795093e0adc046409781064b9488080f703ae025c1cc854f01c2145405a857102fe020c9728061103e22dc4ca899d10261ed437c895509ee0d640438231201204244c980df206e0f0414b823924c2265a07bc0e103ae025c3ab851500c2021c2c1849708862e141d2843d207617bc5d9901f04e203dc35b41d781064b9405a80970a9e038420181090b5a18fc4d3409781064b9404b848702d5025e04192e502d6020c972910101064b9405a80e103ae269c04b899d09160b8c201810883af020c07080b525ca01845c283a5013a18cc4d3910107464b942b8899507221bb482a899281c302d40d181d701c202d4041806106b20adc2a7875725ca03941fa82210f1e22c44d3901b0c7e0c3c3e4848902110886426899483af020c972899b01c2020c972816b012e0e8c3ca858719e23f3c4ce89a709fe075c4cb40e1825e03843ab808325ca13fc110438388be0012070c12f010602d41ac857125ca44040b580970746291482a89a709fe46844c940b581c2145405a861f010e311a070c0b5010633c44d9806101064b944d680b509fe0adc0708869137a213445888bb2036212c962858b08ba26fc1c18415021226bc64e886d078e0c744d5866b06d64ab2070c083230602d604192e5086a0e4488084f501c20d640438a4502d6207c45b88130f6a02d44d588a9013a2e148ed40b586b229140b586f920aa0aac1fa92a9016a26ba070c08325ca44040978359148a05ac31b881f0df2131c45b88b902121ed43db80e089eb020c97284350b0a0d644df84f513560f2415586c889eb44048bb8671118a231c42d87b7052e21ec0978515010e05dc0828547135e048408484d389ee14ea263c56d09e90c6618c8008890f1ce404140e189fe038221ac08325ca0184072434583462642171c57109ee)) (q (ReplayFast.packedGroup 6 0xc6e11d809905c60a8c172c309080d053e16782e301320cd40998395057a1be489980df05ca49844098553116e0abc24a814f050902d662786f9066a0e5415e82e5016a203c08488150b022d541c04313a1721d62187ce7b0292367a14ac6fd02aa052c6bc425986860d0414a88e104b1024602b8091021e32c203ac41910762184156401f803e01d2184c01f06350ba600f872485c7007c50242d9803e278a16ac01f09210b3e00f8a38856b007c55c42af803e28a2156c01f0a090aa600f8b528547007c4dc4295803e2cd2148c01f16810a1600f89ce8503007c4d0425d803e123a12dc01f130d08fe00f8b708477007c51e4233803e287a118d11b08ee10120d8c1b104b908b62028481223508860d289ac841715f491741b1a3f2177410d41af844e45b482741a98ea61d5403f41a7852617ac11e823f1bc5065623d85a8831b05f4412417ba0ee111a055c0ab025d04567b687351f21044e07a893f115a3ea439a8ff281eb1bd444c88ad1fb61cec7d540f38c722b8a077c00d15fa0422055c619083a105c20d402b84b6279a010c3890935003647092e5001a0b64055800d0056008413b80ef01e6403407a8ad707722b5455d843f15a503d61db89f913f627c421f89c281e703bc015800d004209dc0558b3315ea2ce40798b37087e0f1456840f3801a2c9c01040ef8056003446b802081ab0aa434586cc804302ac0109093201a27b40bd89f913e227dc4e189ef1a2e0a6c80e883880430084006401d8a2e0072055d2e5015502d615e833714ba0a82059c33702c102ae00688d5001a02ac05987570f3a157c0798513015b39b42cf40ab81560034806857d0a26424c05980ad016a26bc4d489bb0766124a05ac6f9076e02d415088171166190c18290ea816b1be419f8a07116a2712056c0b30156424c4d889fd142a271c05682a08167403405580b3212626f41db8a09147e274c150923901e902ce006900d01562d245ad8ae90e020352056c877102d02ae00680ab0abe403405a40ab801a02b401583cd09a20a040f183510e2e06541b4836b064e193c079851316be05e4055917d022a3c4414840ad801a00ac2688181075602cc07783ff00360632006c09925ca0032011c70d078a4b3a006c01f015a06a40068b47034e007c50289b900461c4c2ba8113143e13ec36f41a7803e02b401f81a9001a2d1c00f8395005628a450286f90aa6159415e83b30e26069c3ae8c29147a22c4149909310ce0f443448bf2801b02b437c81a9007e007c01589b9067e15d41db8ba9001a287c51e84fb0e1a4b3a0d4c03f015a06a400f8a3913720edc249900f139d06a600f8a391452345c458901b003e1d5c015865b1562492451e400d8d120f4415681e306a2003438b82890e3608b446882e88237078c3de402b8056046c5ac89d7014b4b9405281af041606a41c7811b16b200ac4fd89eb21260cec4e1829508dd06a610581af023600ac0d440a5814a082a0d4cb5915a22ce41e0909315ea10fc0d840a58eae046c5ac802b13da06a44f88b5f0a260292105c11b16b200ac80689f883630b6459941af823615f45ac900d005627e44f69093138606a44f892b911b227dc4f786370c262d7c14a809d15261fe444986bb0d6a121437441a982362d6401589f92126270c5b28312834f32f43ae411b8056238404cc01f13e900ae0d3855f0056026408d82330a26424c92d83d522a609344608a410c6e27520d3c11b0132007c4f18a3d049a0a5484989ce834713ec619411b8236068c2e2809913560ed401589bb0926424c4d441a38236171404c83b702360f5401587570a26424c5959153060a230208dc01f00560264565811b003e00ac04c89e321262d7c4e7809d1a620c4c514411b803e278c51c829909260a344e7855316d628a2053c70d0f49026604c855f11a6029a052d197014a0d44812811a82d7121468640e5844a3a4206ac021025d02d63ce92ee814f029c97289da814f4b940158395142a424c5af9153138e027411288010929026600f92e5142500ae05380b5015a026401585c51486093414a909313a502d60568b27013102b600f900d1475026604c80a7a01a279a04cc02b201a020c5af8a3f0712038441987f9013a424c28989d325322cac9414083803e28ea015d2e5005501f606a83d280c3007c1f7403f803e284a015d00d142d007e015801f036206a44ba402b803e020c1ea85852126293a00fc02b007e007a015c083014e0264041839f015a0ad418e801f00fa042403081a3030e00ac4df87ff0896152c46180e5116623f2056c08300c21d5c00f81870056161452780ad21e21ffa056c01f030e440400f80610056068c4df9177118622cc40386f5010601f4084856d0aa2061c55084f701ca46845e7812e80c3007c030803f830e00fa030c08300c2029e8a58099803e061c53d4061803e0184041818702d61ffc47c802b034626fc0c391010ce2020c03e81090ada154427b87612342122c09783fb1369018650b8083003e276c0308187005606bc03e81090ada154464e84f71192212c2c5848501310186015801f030e06bc50a8671003e28540158187035e020c03e81090aa216143d187610546242a00fc0ad007e02b405a820b0442029c00f81a7201e01844d680a704620abc01581a7050a26fa053c0a7201e01844bd8231055e) (q (ReplayFast.packedGroup 6 0xd54459875d0dea03e417a8371056e4052047c037149e0d6452787570f360f2c07a828107361d24151806505c60ef401b817d01ca0fb40b5811d013232141428851044a22c445c88230ffa0aec0478422823b0f2c1cd874905c60ef40be9049029e421414240e581ea1d5c3a4839f073a0fa41428099064e18dc15e83370df222dc45e882d10262da483e4065806e293c1518281069e0f1c032826502d62b641fa83ed01320da41d1808302f6099c3644065949e0f1c01b834f05460a041bc806501ea0394041811d06d20e7404c92a102f70f1c1a7878f209208ec4588c49203604243e481211ff50476527803705020a8c1bc806501ea0adc18e40e58746347a032c2d9050a08941cb83c1078e0d3c0be869d052e090c04c80e501060e8c52283f1047615dc87f8b630ce2346c15d88c3118a231c05e87f90f6a201432b827506be0abc0ec8709088a0194192811d024214dc084817b04660dec168862282f7159c28a849702f5039614b8225072e0f040be87490aae209c42882d304721be4072823b116222dc157809d10461ed415d8b3b0212068c5c2823284870e741e180830fe2090a1e1c2c1069e1f12121c2c1073a0a5c11283970aae18dc121808f8386023a1bcca4f099e00da15ac16b05b218341bc42a9983e0262148c3c30c8a1dea11fc42100a100763cc801c807f020c01f80f5047e460c12d423f807e096c8068a4e807f0a8c09980f5007e0a440418037016a18bc951403f826608fc01f4291826600fa11fc0f50f1e1e5411f82a90e1e067c20382b511c20a42225c55324f910fe112846c887b0e8c63043a580120e9435186a11ef510d609e8d78883f12ec88c441d8b6a476220dcee31de510663c29194882b067c00f43bb8cd60eea0d3c1a71b1d10162fa916a87f704d474343ef829204f473343df9af604d46c443d7893a01421e9c5591d3d0c1e31b83070ebd0eee1eb880886970d2c54581ab15c50e3e2ae876e869706940cf8aa685e714c48e242cf920a4902106c83f23dd03d64dd80951312083417982cf01ea28fc2ac83d281eb0e3c1a58109012a2624167820d25e20e8c90583df13a203d494e89e481eb0834167808514821d2c04a898925e2281c38a80f502fe0cdc1dd43df841a02544c4838f24890f4e2ab838f0696042404a8989059e03d431f8a410afa4bb21c7c34b0212083407a82cf0f221e5c5208c49147d0d2e04a8989059e083407a857903de143c51f834b0b3e1e445208f2f2092281c458812120363e843e4434b8ab20b3a179d2e513450a7e2be84e4841b02544c480ef220d025614f82cf012a0fbc5204095812a042408580f5041a28fc091c341071d025607a82cf034a285404a8a07033e268c2d286c51481025616781a5142a0bcc5208579041a04cc0cf89a30302157c8df8fe3008212b41a5859d01da0f4c3848601123a048c3e988e7111e025418286650a92343c0ab8b9e87a703d41068a3f059e1f244618643116645cc515434b8a0e0b3a179c7910fe90836106829f834a2852106c20d021213f416780850f2e04cc14f819f140e1c8c09589a31cc2091a14fc3a3059e1e5c587420d86da0b3a0f7c5790a1e19fa05dc797017503d64fb82cf01ea0f540d283d281eb27dc20280f507f60b3c4fb819f053e262207ac2f3142a0fec0f788c311660f7c1678679147e27dc39188e11346067c403898906aa03e42898bc901ea08340bc42f3942a0fec4fb839d069610620f7c3df148227dc1ce926b0f92281c38482c1068e2b642f681ef05e50fee50a83df148227dc1fd84150f921c243878a072212048420cc989033e101220ac2cf07f643f446188b30dea27dc1678797082a28fa1fdc6f507be29044fb82cf02120fec3cb92f3147e230c4598415900e101647089a287f71bd44fb820507f60f7c391920b140e2904084870d13ee0b3c93588c31db222cc095880716b2268a1fdc703147d0f7e4fb83df142a0b3c55a898907df16940cf89a287bf0b3c4fb83d521ce0f4e8838b5913110ec687e8108875f168c2e0859c874b3e343578fd2871f15cc38684fd0dbd0dfe2ac85b6864f020c42892e5050105ae15582d9055626ac0b582ab13ce0aac04289e90af619e437a855d0f2e0c9c15591610cfe107c24e812f1326067c4bc850f06f604221b6c79721f905ae15582b1138205ac19382ab05260db405c89dd13d243f4084863706fe20e40f989de86ff1c344488893112a406c45987b5249221449488623076207cc19892a5153d0db62ac90cd0b4a15f48e991dd0cd6167c242889709e6144c2888a4915322a74309862c82d70c9c15582930f2205aa19ac4991a2105ae31b89e9066a05ac4d5434589fa1b4219ac851092a264c47089d682d722c445c901b0f6e4bcc084840318ce05ac4ee4327856e0aac4f2431f8ab64a220c1c305114a0abc1428639059d011e0c1831b055608dc013863303020044023831f08ca126401b431f808e2f541bf836d004e18cc33d431b86da415201fc03f034a096a172c43d015502d605a808301320a8c1d0831b05b20b8c82a929d04b61e2c172431b816a020c04c831b050a08941c882a305c61bec3c1823a863702d4041809905c60a8c8498e4304b60b96172823a829f0af44588823044a415416c40b5816a4b9412d40b581320b8c1518565029e0c6c1e5878f0169) (ReplayFast.packedGroup 6 0x30ac77983d31f150316035800508e601740198ef1025a103c23a816f1de605d460180c5042a3be439d8eec82eb05bc779806b000a0e44255416f806630ac778412d80663bc42fe86071de61cc477d406b80660abc778404989a200cc0248efd1de23bcc3988efb0e6e3be4575816f09fa1a0c096801f089e173417c8841105210b400282d904b9012600180331de21a0c2688175055a10cc2158d8b00d60124776873b1df2483458b80f90ba90ab60ba80331de21a0c77d91f70e6a3a64776815f08561f3a0bac0331de213f4595801e82df362c0198ef109fa1a0c2688ef30e621cdc39e8efb1df23bb48d18edb009e05bc096c0331de2181c77984d10e6e1cf477c8eed06a2429a024c0491d3201342fe812c80d7012474c804d0bfa01ac0198175025b04cc0198ef106a204b48538ef880931f2c156802f0f9601ac09980331de2057c02480710f7e41e45068ef91c4a085a024c0d30092013c76d832302610ab601785fd00d604cc0198ef102f242dc0ff8ef91db6283402788450f8e01c210cc863055905be01785cd0cea007c3df844f056900ce01980c18a22000a019c0330432362c0b780c11de647ec752421981821e9c779403381823bcc01987a71b1500ce10c8eed006607f476d403385ea00cc2718e9880670304779839923f6017477d8cb11bc23bf401985cd239e03d402a86d50fda3bd483c91e485eb0e6417a8518873303041cc8ef2843303047798219073304640024219866203041208c5d07321a3410c4399803e0cc4060813f1d32223430582188727144c00142f58b323bf215ad07905e9050e25080028183050c0608d8b000610bc25091b90009050e0608d8b085e050c77d85ab09c2418c03180690bba107470e8edb1dea1dc48dc82b5000a11cc77b41438182362c001918f1d3210bc0a181ff1db600bc5f241439b16090462e8eed042e050c41f850f09ba09f400f40c180063e2c2878c5d0482137413e801f231e3a6410a80c087231b6c77e437b933a03bc00f8379834a26d21b9c60f0e221d121b2c45508ae36da1afd1e3132102962af80a5248e0422193c63912a50c6e1cd839913210c362bd8002861320a412e40ad8f2e15740564307a39e03d2115c55304550bfe208861485ab104416a42ad88220ab217cc41107f10bd620883fc84bb104412e412f884e04ba171c503025d025e152809685b3428c20d42d387de0f7a167c50f059d060e31981828137158c04d405380a61012052c26501490b4604c83a8856b014c20287ef111609cc2fa86250cf9025e1e88096829704d40a58eb68207006c08142af882604ba154d00f003d0a8e4fe81a1132d0a464d381a114310a164d887570d3a293c4df83b90f3a07cc01a8d171162406c92483b0850342940974275844e0e7c1e48384812b04cc04a810884cf04bc20b8d86812b096c085871509a20bf409585a50e461ecc76c88c50f321ed404a84fd067a1c9c4848ec884b71b6400f42438bfa0654207423b93922652049c343012506a60c080b5816a063e4d8819f1331046e0bc85cb003d035e06b80db01a305c408d409b8dfe2e8204cc55d0005023629f84b501360092041c05d08d60f4c2074073814e0422032c64d01a206a4259403f921a2442007c3b9001d000e00188e1007d018626d852109b1010e37a800f8ae61c3427e92ce8007003c01f80ef0005003e01f8065001e252c07a40238aea008a007c03f054605fc03283c701324b942b2825b0086003c2c180830e920e540308285092a22c41a6880300e6042407287090f9a1e1c16c866b07820a5c21f4073807e15940c086168087019402180618d8600fa021c03f054608ec2bb869d00c21e6c039809925ca096c0bf8065078e0e840c0828500860e440c782d925ba43fc46282bb10b60e140468109021613f429d418f807e0a8c1e2869d00c201cc04c92e504b60d042b280650742060413282b50d7e04244a0818f19d1039e1a084fd0e1a15cc0734239892a1be445140cb888612642bd86990f9a120c06586c0846712b463642238a26007a0d1c2f1003d06360f9801e82f7144c7f741618af20d920a9d1b102a60be47bf414f87ca26d208ecd59027a375a08dc5c9003d03962ba810b09fa0d0436f40ab8342269203cc079080602aa05ac1a50356263a055c1fd03fe02aa03cc83f00f20d641fb8109001a293a047c3cd0235019605a803f85460a04527803700ca0b8c1de808f010600fc1d180e50f1608ec18487c9118a206408e82d902d60f2480a83ed01320cc41c982bd0df60584186822302120764143831b21d104761518a4f011e020c140803700ca00fc072878b04760c243e488c5103215dc34e83a305c60ef4132867106b204741f6837106e6053c1428fa701320cdc0c6876a829f19c4132869d02fa0e5c112829721fe0a4417f876a823b00dc5278065011e00fc1718083050203943c5823b06b20a8c18487c9118615dc0be82b1050a0e5c49d82a921fd039634e83a305c60a8c0be80e504ca0d6492283f5148a0a14149823b06120e5c11285770ce243fc14882ff192d039616c816b23cd023e03282e3006e293c140808f0736155c3a4817d06b249141fa8285052605ac15b822501ea214418388b1047645548e98098811f0a041cd855700ca0b8c01b8a4f0546023c3c7823b1e5a49ac04c88c3073a))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc2f081071c3638c4534918f0fce384c8c0804d2315041e0b3802f0c3a074c00b8475006e07fc10885e10c3616c4239828b02da4acc2718e23020e39320b6c04f0332389c0b68e168333013c13586a317b248d40d28acc82db04f40364167802e11d401b81ff042a17842ee8d671aca35ac53487df110e11cc0248d6c80db00b40368a6a82c31a8c07a41378b32000a061c21503fe005c2cc8d9880e301042bd92b080931a8c312826b0bea19da00bc071009213cc2f081a3000a17742ef861d0b62030c09b8fcd05da005c7444137834617841848005006e171c09b40c380e201242f081a3042a001401b85dd0bbe36dc6dc8d75047a0b8406181c480e317840d182150612001401b81ff0bba18742da85c700e236dc09bca6b0fce210c20080c38186000a038c1d31e9a3ef453587df10de498c7df84811c820e9c3a682fd0bee3f0c89a82d8809313042ee92890c3a05b4088918f00a2007c03880488223137c8ae4071834608540b38b908093068c0ff82110c3a018c08e81110516000c06189de806f084410a81a30bc217742ef861d006600dc7bc80711ee6366c8c78ead002e39e40b6813d0091047623c84ba809332bc656801f0a5a14bc8564017826e005a01bc4750bc2084401981ff042a17742ef861b0c3a171c08e8359006e058424c801f0af616641618183061e001c65d872c806f04741a683590bc2084430d861d00a212ac221803705d2146409580491d5d00de49b803683271b2c255411d8006064c0cc918f0422068c2ee811d063e3ab485d8e368333064c8c781ff042216640b7811d03e611cc2348e3d1d6a066c56441938bc2084401981ff042a17742ef861d0b8e0ab40b0c0491f063d047bf8d9d005e054e71c806b08e63e020a8c61b0c3a113c255811d8ab2030c23a81ff042211cc30e861b089e177c0a8811d080a0a2c2f085dd125e454c02481531be1047606182110c3a01442bd844f042a17748c78161016e088c08e81a90e59047617c84570239058612f892f0bfe0bbc77f415188d611cc23a80510af60604077801f02a217fc77f84bb0326402c1d58ee882a30a2c17191b113b606944d540c38c3a113c10881a30bc217742ef800502c2030c3f690a902a208d41c18ee907f9058622785e10bba2294252838f016e0e0c44e40c38ab218740cc81ff0422085430d827f0186058213fc61b0346085410881ff0332104422785dd04fe463c1dd8f751e7e3ab422b80551bde3dec17785aa877707fc10881a30bc217742ef861b0c3a1834202892f0706454c18289d3132203d41dd828a84ff18740cc857b089e07fc10882150bbe186c156859b0f3a0a3c8a98405125d0586028857b0902118c13f84e700c613a40b082ad0f3a430c8a98923125d104e23c85488823177407a844f01de007c2af857b0b3a463c1f78635137a101e0d28a16833315ec22781ff042208540d185dd0bbe186c30e85b30b620d641a9834d003e0664497839f0dc2101c2af85a50d361674138918f08f60fbc08880f50c6a279a203c44f080b0bbc1fec5e91dfd066622785e10bba177c1fe80b70706060c4e9819913850ff67f185a5237e3ba449590970c023bfa1fcc1a1142d0fde6b581d31c950fc62cb85e687df3b0409e8db687cb0b8c1f243e985c6154c1f2c6f90f410f7e3c487688347186c0d180f4879b17a47c543a5878a1afa0d1c61d05be12142ee85df00060f7c0d18379021215648ee85dd0c3616cc2d885b5145e1c7c386800903060e7c15886e10d360e921bcc5e90005068e16f8003090a0f34001857b06f2068a07fc4cd0a92010407f912487bf12142ee8d1087a717a408443cd863e283a1e1c1810b790d2e762813d1b7903ce1a58639132206ac0cf80f2878336f43d38fca877b0ef48dc81191b550ef66d387a71f2d0ec609e8ecc8753143c3d443999f8e46e46e3439182321e9c6db43478e1a4924900873e86470c8c6e08c2b1b8d0c8e3d381d31fa903ce55e80f315cd0c2601c800485ff0cec3878ab6823b04740a481351ab50be617c8149026a360a17cc4351cc90bd61c6838b13210bb67de92db1d810b6616c8fc52372371216cc2af03a636f215ac347073a0b0492c82b720c607ec2f642ad80e23dcc8dc8d9c84bb304c3e585ec8487473c34187448483048c09a80e684331a0c8e78f7c83fb000c00f81fd03e5018e031824283fb1e444c68975003e1e5c4c5810903fa4bcc46188b3101218cc19a41fd84b625ca0dfc7890932156c3be81bf251106ce1b391cc82eb30ac6e5416f88e60a2a09dc041165644b2096ccd7250a132203cc00d021101d6378871e80e30abc0e98d9a809317f4019821503fe074c6ca82af0072176c6cd84751ad2012431085dd0bbe367c6d1806b08e63682035c1b30bea014c31287ed23e21bdc8604049842a1b6c6d2403380663bc40358d8b03a601c40358d8b00663bc40ab804880e301ac6c58033009601340278e1d1d323b6c0388eed08ea01e2038c06b1b16013c76d860b009a3a640198ef10e761cd477c90c51df501260358d8b005e01240198ef100e208643e1406b80920314002806b00663bc42198ef31dfa1cf42e687370e623bb477c8efb10fa07f474c8edb0be201d473582ed101a3bd422986ab05fe0c2443c4075827601d2062c42d00d701ac002846b18ba031412080331de2) (ReplayFast.packedGroup 6 0x38d4025806c82831fb43f990a923020b5c0378e5c818b17d40298f2b1c3101ae30d804d000a005c2f085dd0bbe171c7db8f0d1f6200e40628f7103f63d2c23a84731c7e01ac7d940c588e605847d9404d800629cc002c61d0bba068c00b8003009a166418f8005231e144c018ceb7003e04f40a58da702c63a02002c003009a00c42d8861d0bbe17740d1801700a216642ca85e1000a031418f879107be186c0a0815102aa007c08ac0f501de04520a8d18f1afe04fc11141418402463c7c5805d0a1e246438c82f70249031618f84f3000e3e647e6803905ae1f9c8c082ed00c604fc722801f00de143c7c58db681870f6c4d8404d8062000c3c885df0bba0f7c30e8051002e178430d804d0b2e12640628213040205040a882e3003e03bc061849902a61cec7c44153822a03d20a8c5df0bba178402680c50402084c2e3815100663dfc7c18f41007211d40a941518c3617742f0803100061e4402680c504261874028859709320804061c58308ea11cc2358f8b00ba0a3c8f0915309d6030c3c341418402084c0a08f9d1e023d947a48a690fbe221c02484731f3d050634183d2818b000c02684990b2e187402880170b6203140a88b8d1b5204bc0bb8d7d0282007a0a8c1d319a604bc0bb85af003d0316001804d0932165c01887910c3a014400b85dd0b6203140038473025e05dc00f803f012624b4106412f88e24aca062c003009a126401887910bbe17741ef80170c36031407a81032126045601a8635134a0fe44de4103803e00fc04982c103a903161ef8499060901362ef819d000500c60b385dd034600c402685b10c3a005c7cc85e1000a177c7e6803905ae1f9c8c0873b079a36dc02d82ec809b01342bd85dd0062001c30e80170bc2126406291bf1fc60e84020816508b63ba41f884ad1dfd03162cc804d0bba00c4003861d00a2005c2f085df018a05bc09740c58b32013401880170bba177c06283c7025d031624c804d0bbe19e40188017034617842ee861b0c1a03140b283ed052605ac07a86bb1122224c80d88b312520c6c40486e3133903162cc85df0bba00c430e801706d2040c08a80c5025f24ac18c4115802e17742ef85b10b6a1c7c18c4103899603ce08183fc809b00c400b81a30bc217742ef861b0f461e7416884a5071e01342cc8115063103161d4812104020c92026c0051f323f3418f82db016e08ec6fc40318bba177c30d861d025e00c402680c5063e05443ce84a5071e03cc111415182a2177430e861b0bbe00c402680c5063e0e7c0c141518bba178400b861b018a177c230879d02a20596158921882a317742ef861d0c3600c40628461009a0c7c0c1879c818b177c2ee8164809b16643cd87a30746064a018c12f0bba177c30d815102ce066424c81b305a21294230838f0f2e02dc018823b009a084c0dc91531be61cec6f8404d893200c411d80b7002e177c30d861d023601340fd80c51bfe074c6b140c5893208ec05b873b038a454c6f8404d816e005c2f0861b042e0ae413280c50b8e1cec3978d5f1bca37ac700804d03ad071624c80b7019205b40f181e5038906e6109820102d9031605b80c90bbe186c30e8dff01e61cd40e9801f1c1a358c3ee892a80630dac1b3861b018a07ec15c8475006104562f4841c818b186c2ef85e1002e12640dc80b70c3a16c40628915022a454c0f181e5019207160878124822b00cc16d8f8303a6368a062c61b0bbe178400b81b906ce0da430e820121ba0c94495816d22a6031416d81151f0505b61b5836702d906e61b583670236084c10081b922a605b60b68288837346dc06241b38c361e740b381990932005c2f085dd034e2c540c141a78562060a0ccc1670bbe06720b7cb51045d059e2ee85df0c3605920a8c5dd0bbe186c0a881658f3610f43d14151802e068c2ef861d02ca0f340a84165802e17842ee861b02ce1e740b284990c36060a0b3c499002e17842ee85df0c36187425284610d220e3c05b816702de06646fa81d31ab9066622b81e882df3c040e98d8c82cf0dac1b38499042608040d38167139505b623b81b282cf115c23a8ded050e454a0b2c2b1162905467ca81d31b4d04be30d80f4820f014404140c386ce485a036c15500ab00b40b2404d85fa24aa01bcdb11ba2374c6c98053007206e200bc055009a005c01b81ff0bba11cc036826d04d23d5a036c01708ea07fc108847305160cc42ef861b0c3a1834036844f02a212ac1ac83530cf217a40fe89d707d2279a036c0030ef2277a02ac61d00aa074c01b806d14d21f9c42187e3101608f401c8017009a07fc10a861b0b8e11cc07a86a31b2e09a4061840080ab00dc0368a690fc6202c11e801700aa000c026847503fe0844239849905163d544ef80c3853a0f540a8406d802e015401b82150bc2186c30e806d08e60584790406d83a611cc0b08d9080ab00dc0268017042a18748c780550096030c03680030266044409e80510b320b4c62a872c818701540178037002e11d40ff82110bc2186c001859902de3bac0cc84731e71015600b82150bc2015409b8d9280ab183430e84f3034604bc42388a7231e00dc00b8215066229a43ef886f000616640618d8900aa1d12026c167005e005c23a803703fe08542ee861d009a38cc1fb918f1c2a04f45ec84731ca501360b3802f0c3a074c00b8475006e)) (q (ReplayFast.packedGroup 6 0x2ce0ba8dc4813f0014831401d8166010407a8003003a027c3cc87710006025408480730e461a0c0bd40b3813e010407a801f033e02cc95b80028167007c4d781090ee21c8c03980030f3204340958ed8813f010407a808f9112000a020c39b006a155431a86e31162406c0208c8f011e027c05989ab00060aac0f1909d02da319a059c03507360104371809f11721ff432b89390109027e01a8555073618d464786e31162406c4d783bf0ee9023e4368108808300d41cd86e31162406c020808f013e04243d989ae813f023c0208671006a0e6c37188b70f6a100c04f82071355027e4d789ad239e1c3c37c83370e81023e02086710cd600d41cd86e311721edc45b87b50c6a15540c3809f1356012c20189ad239e254c14980a5003e048404740a586820f9204fc1090096027c00f89ad0df20d1204fc04b021200d431a869d0ee20d3c4d589ad15021c3437c80b70cca053c02984191c090106338866b006a0e6c37188b120361f6c31a869d0f920104021c70d021101060cf801f0f921c24001857b030e00d4201850f00a201044a18043020a174c05e87d5219e021405b8665013e001c704859708e1010e001819f003e061c01a82cf08ea433c04280b70cca027c6ee819b1ba9010609090be806b26d402089f1006a283c00b899d0006010c5178ab50829010e4da8577008227c401a8a0f002e26740218a2d014a28048c988c31166201c37a804113e200d45078017133a26d4001819f003e03e428984ca814b01044f880350096283a021c04113e200d450780bb000500d61ea804113e226d40018035034a2d6400f4041936a010450781a106f501064da8003014a007c0cf899d0b4a28bc02086c5140101064da80a5003e067c4ce83a12592000c4da80a5003e067c4ce81810abe3f8c8df8041008615e425683c701661b0c15b80f5000616945178a2d072a26d42bb8fe3013a272c0c186ed02d502ce3a788a507ce2e742a4825308b5010e4da8003014a007c0cf899d0b4a28bc1e283410212042c0918a2d008619e2052c9b50006156428992e5053e267451780a5021231243488a2c814b000c2ac8513053e28bc972899d136a07bc5168f2f01662802011c3410df213f40018023141e154c42688b70f6a049c052874280470d0437c84fd01ce286401189b081cf4ae400140a5868a1c244fe8a190f1a1df2042c06f010a271a037c00300de0424052836d13a5029603781091352000c2838559014a0a7c4ea40a5800643f400185590f3203d405289c5016625dc21080e70302312a073c0510006319c062c0030ab246d2059cc670a0e15e4090834f217e05cc0bb805d0c0e043c2168185020d02962bb9193118622cc0018507014a2cac4e540a5a1b614f405289c2812b43f4001406f810a271c001806f1386025455a89770b4a3202056c0050cdd025604289c700de270c4ea89a925e6230c459809512ee067c052c8e113210256001800d06aa144c07c8173132205e4056805913a6201c37a8c19025902164d481a1132203bc0d2897680e30ecc19c406f800601bc4bb800d132201c44e985590a260a7c4ea8c49135101c6037897700064bc404289c513aa02cc4d4406f868213f4037800300e2274c04289d5004626a2038c34109fa01bc001807113aa16940ef8509132101c61ca834109fa039c969835e80df000c37a86f90cf2274a036ca2d134a027c4e9401580b20052035c0b5003d016e09f8da880ab0014865405383061994004404d963a000a025c04b0806012c00182050f2e2b6415b82b5009a1994182825d03f20c8c27184e1221101361588ad88097012441f825c80931474001403789aa000a019c5770abe0cf438780952326108446282e3239e47f200bc83d000500562ac8089002a141c11440058bba178400b80050066129c2ee8037000e012c024804d0c3600142ef85e1002e00cc00184990c3a16cc2d883f51fd6084c0b582ab0d36014c00f829501e615ec7f18a6f254a0ddc03840538006029405b80530ee63822029c0b700a627dc11d86711c05014e7d882db1e6d00de026861b000a005c01b80328097001400b803307ea186c019804d000612640d380490c3600142ef8017009a00cc2ee85b30b620fd40fd816b05563d6434d84751fea09cc72a4049800a00cc8de804c806f000c24c81a707e900ce035861d00a2013400285e10bba177c0198ffd1e6e00e416b87df0fce21bc8c0803708ea396201bc00708e611ac7fc80531eba080441f8dcf03a63d6c02d8fe4806701ac0268005002e17842ee85df0c3618742d8803708ea11cc0248201107e11ac239805101ea00cc35190031e72374472d8d4d03a6012c7f4805500b74a1c12c4033806601b46d280390fce074c8c08f87111a016c75a4049851611a40248eeb1e8e3d8c7af82db047a1a8c579831113ed0126024806f0bea014c06281dd0f960c0c72f406f9f1e400c72d872f074e401418087cb1dad01263f687ef2152222c0368a6900923ce2036c033249e3e4a01bc06b009a001400b861b0c3a084c0fd80030932177c2f085b108ea11cc01b802f03a601b47f490031e723d7c446804f0e160152036c4750bba177c00187690bc216c4036804b00de3bac7b1830500aa04cc081406d9c9e38b4446806c80df014c3f9918100dd00de6b780371b3101b60a080c51ec6) (q (ReplayFast.packedGroup 6 0x64a04dc6d504f901fe00c876306f2042409b8117098a12c42a1809b0c8e196403f90ab02b2069c08b80dd06ea17f42068907026e053a12ac6831fb5006608b81372022198c33281a702b21d8c3b2809b06f21c7c207801902122f140a7c68304ee03d48e78fda811b0234090814f039b0cb40cbc83f0435053e08b80510c66009c8da408d8c66009c06e825504ae07340cb846b0006053c205808c829f04dc084883f029e1a0c8d88286851f1a0c084428b862a0c5a094c471025102f603380bc850f26ac4c981a113b50a0e32f91f90c5509fe0ad906284fb05b40c9427b91c202d605a847e84ef1c341344263861a05b409c4185853226aa087c2851379021e0c2826281070674043807b02de061c256825b02ba043c02890bf030a181c04142758bfa09ce0a1812084db1ac43578fd48467061c119426b8bfa0482119c16d046509a614889be84bb1b3c4938087024102ae05589bc80070fc40014015802a000a09dc13b0005096e4668002837f06fc0014259853e000a0c6c18d0005032e06580028447088c00140838106000a11fc4c9000508f620f8002846f09f4001422f85e6000a113c37f0005085e1d7800284270cd4001420b8416000a108c421000508361f38002840f169400142058d02000a0ffc871000507ee33f800283f3198400141f58c02000a0f9c5a7000507be324800283d72c9c00140b98172000a0efc1df000507a60f9800283cf351c00141e5a2ae000a0eec7e90005075e33c800283ab1b4c00141c5a482000a0ded2f1000506ee5ab80028373229400141b3a3be000a0d7d2310005069e46f8002834749bc001419d98ce000a0ccc4a30005064e86f8002832319a40014189a13e000a0c3c579000505ee2c7800282eb1634001416f8a1e000a0b6c559000505ae3c9800282cf1e3400141658afa000a0b0c7890005056e3cc800282b31e5c00141578f22000a0a8c49d0005051e24c8002828b168c00141418b42000a09cc59f000504b62ce8002822f165c00141018b2a000a071c593000503762c8800281b3157c00140d58ab6000a057c2f10005029e5958002812f025c6dd81191b91025e3d391b91f91022e0c7847e81130f5c001405f80e6014a02dc0030a220142019c00300be078c04582770066045c00185cf011500ce001803300be07940f190930756157c02d900b000615e484b90be80b7000c283803380061f64001805f0116025c0f19093025604e400f81e5032200cc1d5855f11ca029c044835b00b5022600181e5011212a486f40a7814e079c15281bd19be07d43708003037606242cc86e4814f12dc16486f30986037204bc00304ee0c82045c05f03ce079415281e3032200cc84983ab044e0604092835b012e02bc06a808b0a7e15041c2828311c612d406d84b70e52029a045c003044e00cc152809701aa017c0f181e703ca064406c87230a0e017c113809703c600cc0c882a503ca079c06a80d90006025c02f81e30e4615e41138033054a0354849835b024a064427783af21261f4c04540d98006424c1ad81250756157c76f80030abe0604053857909e214340448051024217fc1de40d5a126007c13d80d4815f424c02f81e503220eac113837106fa07ac09640a7814e042204bc0030756157c8058003012e06041d583ff07a215f4080875100be079415281e3044e1a1496188e5035e430a04bc00303020eac1ff857d00be078c04b80af2586430a02fd09300be0aa206ac0030f3a063202fc003212608b4019835b00be050406a814521fa04aa06ad093045a00cc1ad812500be050406c808b0b9608b484980d5212d0366849822d00660d6c092805f0282038c1d581810f3a0ffc045806701b1051664d814502b6051c6c4414f88e619b2066c1571d8d017e02f9093201e007c11680330206000c095810906b604942cc875b1d7d017e00183ab0abe402c00185110006157c0a58003212608b4019835b024a0a940a08227201e007c1de805505160a2402f83d10a0e0334084414ba2c2000a0a0c003028214440c890932209050600181912126157c3e990de825b000c1d5925c81c708b407141038a0e000a071c6e70006424c019835b024a215400f83ab0202042409580cd8e46029e053875b1d7902f62389150815302f401a405b8152016a01cc03901c5016e081805a81530564045c103247900ce00183ab044e06048df8fe3054e0f2491d80a3015200cc43280cd222e34ec045847d025a3c4419782c5046d033600180331fc6028c06691be825b000c2af81810af212b411f85488067000c540833107920a9c5ce91bf01be403c849825b0b4a00d409180331486282436289f88067000c8df80df07920a9c5ce8a810662403c01a812310a603d4849825b0b4a04b44f5803313f504b6001900f006a154c8df80df07920a9c5ce8a810662048c42980f52126096c2d282270abe060486d88b1203620540968a0b0df24bcc91b8109057610840288274825b000c1c080732136319a091c9bd135e112c4d64121800a1882085c3c720320c72032c6f9217243aa01dc4430afe0192009c8c510b60182008c013002200ec39941078d060d1a02dc05b1b01040e0ab85ae81e70a9434b40e98806028205ec2df01e90286001850f01d212b47d18c670ab2102c235805109d60614012810f0142158205dc50b0f51) (ReplayFast.packedGroup 6 0x37ec07a8545022e04bc27487cb02be16ec2d880791fb602dc01284cb04920944383828b02c201ca085cf9b0236055400f81770f9612f408940fd826e0e4c73080b481f3059c10540f18df22134879834481bb056c0ea40db87d6050206bc2b103cd034e0a88120816311cc0ba813722f2059409b80e308d611cc3c0826f0b7d027e04c81dc80cf019c043c15101f9006e00e826901fe03d40a9810f1332006c50b4067810645fc1c980a700ce017477f80790212000400e80ff01ea0c1c34180b11faa09dc0b081148103007407f811480cf0e4c1314031813e01a45da401d8726019c18681fb014e007404080ff00621c8c03982b100a50076040810901fe00c403c81bd00ce029c00e80db056200d40378665016e060c6fe806d0d1e1dca018c08100f20d6407f83f502b2042406b8031063a0e7c03780f5014e00d433280b70306036c0438f7f052e10ea018c0d701fe00c407a808106b20fd4084815702b201e43918073014e00d4069801d01b63e1406e8fe70c52469c004910b0c6a236c1238a0881bb1a9c3518fdb04ba002206dc04d0d05035e1ac8a8101020fd406b80db014e034a06dc3c900620d641f6836b051202041fa91c30216057406d8f1081af0d64540808107ea029c0f180d382ae1c8c02f40b1a39e0952043c3051bf9019e0b68258806302c4043808105ca03c40ab80dd022e029c0a8846b015e20fc069803102ee035c3e58067021604c2078c08705ca054405883f5010e0b948de80d381fe021c1a78307010218240398dc903a63f6a058c04d061a07ec0408087107e05b409c83eb02f205dc06987cb00ce4acc09885bb0b6217b43838112810f021c21580fc810f17f407f81208103020c1ac816f02ee047c040818702da12b40438652810314cc04481c480b305b41c981dd004b0e4c0538357072640ac0408393205603e40b9805901fe05b40d78001182203c43ce825b095a12bc258802509961c1406780b106de236a078c39301f20e741aa902b02e6016412d84ad096204c40788ad8824b1be41ca824080bf05640ad81df00bd048e217842908623b3c7618d87018209e208ec44d13310406186819081ff050c07ec39304f903ce1c980a681db050c0ce40eb845e120a06dc4af0dd608fa068c32d0166198a063c32d0166249a061d1b90232372a059c05d1962062203dcec502323b4202dc05b038e01ea057c0af0f4e074c68440af973230ac5ca40a38ba204ac16292de8137269c0cf89be811b05b40a5407f80ba244c869407d8d8e1762031c147003d00764df89bd003a263a02ac0550646018c03e8007173e01ec0ba821308d612ec046407b81c601ea03ec0e3000e1e9c690809b00f7019c03d807f026601f204dc7a70762084c111406380aa0e441cc40558bfa09cc0318055013636dc1578dc10202373a04dc06300aa074c8dc8fbd02023f42031cb9f237233da02ac193231e13cc109830d0bfa18340038063013636dc6c18d6b0296048402a819b0dba056c0b580c71b3e00d44de80c306ca114403283131ac226b437a80fe8137064c8dc918f04260c341f780af003d023617c822280ff0c34235803080f7051c11140698bf20482022c0b303a61e9c7ee40318006152402d8138803747543e4401987721afa000c045003600640008101026e3ca496d918f09c6019c3e589270212025c0dd8159006201ec0348276808b00041c9804480f7138c8a84069969a119c3324045803200040818a9080370004080801900ce05ac96d8a5b003601140ad80b4808b119c07689068047285c01189ec8033000400c8222806301e413b401980321b3c000810102b61b5c099816b0062474405a8045107e03f4470821b04c20f8c52b404582060002018c133020602d471084671dd2296c207401b8726000200cc019124e1d940ac8001081a05ec0808051072602d41e1900a803300040bd8101026e014400c866502b21d943328393016a060480583f3178a047488f401980020e4c0548019024200040bd8101026e014400d81810f62028c1d5900b04ae094c08e80450f3a0734205892d01d60d6c0928030808b1ec4129825702021d8c02288f7043620fc03484e11ffe241a00dc0b500330564810839f0242000408081370c6601441588939004e006403d883f081e086c10f801b04960f84165407b8c660ac4013819512260a0c86787eb039d006600081030659000600c815b02b2249c090814f00f600640ad8159124e048481086650c6611d423982b11272433c01387eb00fe017410d821f01a20b9c1f0800080ff00640ad81590cca249c49c815720421c8403d81f5081d01ee00c815b02b2249c332863300a209f408b812f0562009a00cc09b04d6026c03d80ef01b2006417280450345006604d807b08ea11cc03f840d11c2006401987b12322023203fc07b0302014406c80dd013611ac2a480d9003212c4483407d81b604a203dc0b50136053c23a807b00fa019c813840b01a205dc18380df06620d5c147803500fe3924091407d80f6026c0a7847308ea01f433289270f3a0234207892d054a093c10e835720ae0de203ec09b00fe053a03dc09b029e11cc2358475022e03740288083010201ec207883f22fe1d9c2dd89270cc603cc2a481a70ec61d9426581cb096205740b4912b065601f20a7c2e5033a017420789270132)))) (q (q (ReplayFast.packedGroup 6 0xcfc03f80a102124bcc13b803e80ff0c3400983d501de01d40d08059132a0cfc07a8393042e05448e782690aee0a8c1998b7502121bd4256807e80eb0c34009839307aa01a410b80ef04d2005401e82ef016e03d4087815101320eb48e781af0002318437a81070212004c1c9840900ce09ac057844880d3004c02c89ad01de018c1c980f5007a00d40d380ab1a2e1be445b88bd0f6a1eec07089ab02da1f340ee87090501018e19f89ac808f004c07a8633033a121435d403fa402090a01ec0a7018200fc1ea8051008e051c2218013061a09ac1c98081007a1e7405a81810ce5011e1868013028e110c01f83d50206011c03a80c1019612bc2978189232209c40348693019e0cb42f28196808f0e4c1ea8181016900fe01f80c1061a07cc01fc0a7002600fc02380f5239e018c50c808b02120e4c4bf8015031e1afc470809280c700fc023806301d225fc496875101aa029c0d4891280c7029c01f8047072625fc0d4830d00260f3c06080ad028e110c0df8751097608dc25f9203088e032c8c8883f0166086c10f834904c1011e02380a70182022c1a680a3078e20fc19280630655028e1a683c7003a028a01fc03f017a011e0ab81e8807f011c4cc89b113fa03cc4bf808b021200fc50c871303f2285c07281d0808f26c4079819f12fd00fe18681990026011c06189db01ea26c496e88c50f6a27f405384f3072600fc8e782cc81871dc405ec0110117051c0ce404780261dc406a80f50886029c0458011080601448e780470b5209ac27084e317f634a4621870f1e11011e22180d5008e16a2045c013061a029c1c981e90ee2022c0f0879c802301cc00840b38726031a04bc3bf05fd023e009826a811b040c1194081872602ca03fc16d098901ee0b6861680f30e4c3d54005800a09fa02dc39300b501de1c9902680eb03540e0405d80ce05c2029c39302f1008e1c98052802b00541e283b7143100564d883b9137d004e1868013028603fc02e802312fa00544cb80d9025a06cc505810311c2042409289ea802b004c011801513fa03fc0d5897c802b0c3400a402381fe023c05a830d011e07ac0a180ff01b204b403a897f02062384011810880eb0c3407f805d011e050c06c812d036601d41dc84f301da042492488c3118a22cc42d88e100ee2134110897a80eb263450c805f834a26fa02ec1eb137a07ac07f898b00262824047840680270c34009801582b6050c0b6814080270c3402f81eb01fe004c00f898b040a039c279898d0e1e01d437c827b12f5004e186805f06760bf40a180ed0212043438981ab02da04b4009805d0e46050c07f80c111c20d6c75e918f002a025a009c10900ba13f44d38013250101d619d86510a36220202fc143033a03fc4bf8143021213f4086871300c2216c46287b301f2286202ec14301f1015e08e803480a7019c0bb404382a20642017c1dd0001004600880430eb60422008c30d005e0adc391801d0256314c6288043002205440a382e31d920ac402981b911e2075a008c02f056e1c8c00e812b18a63144008823700ae361c02e82b101a214ba02ec0d5061a048c09640118e4600740958ec3005e0adc07a80751d9e1aac352801100123b540ac805f054e18a202bc30d0e46010c06a80db02aa3af2017c01d02561c8c03d8ec3061a01e422780d500ae361c8dc82d5109e41e401790e3025a10bc767405780f61c8c00e812b1d6601e41868ec300ae46ac7c5860300ba3b3c20786b10862037407a405780f601e40c48057061a00740c88cb080f70074095872302a2010c1718ec9026e004203cc01d02561c8c7598ec300ea3b3c35880f502b6023203ac723003a04ac7618075020202a203acec30c3e3e2c13340638c0e01d2022cc4d13f500f606183c08077018c03c804500760044099807b041e00f40a18473026a3a3c73f8e930d4e03d203dc133008a00ec03d803d807a1f4a03dc07b002101e601d801100f2018c10a807b827e0fea031c0450076019c03140798076019c01e87d3008b00ec033818d0076019c0a28011026a04fc03c821500ba1c64022407982c63a1a022ce8b02323a3a01dc045007605d41c980510022018c169813d175a1cb201dc03b0f4e04646de403b8076372c2fe803b008a0e4c088807b175a014403c847b047a0b4a03cc03b1b96011409080790d7a0e4c08880ea80f300ec03c8dbd00aa114c01a4079808a03541c9807880f701141c9801f01aa01e201dd1b91f96011413583930222341401d834b003d00ee2fe80d51a22110c35e803b115d01e60888140808b0b6413a8044808700740fe401180f63b140a3807b1d8a05440408ed1017a3b2c1c9801f00f63b14071839318aa315c03f85ff00f247ec3e98ed90022010c04d40bd810230ac768408180f63b140a1815104d501ee0f48081018201ec8dc8d8880f703041c9848500f647ec76c805d196208541008ddf1d7e0cac754845506062802040c485028901fe6c4815105d63b2c21487a680f305943a891fb00fe1e02012c393034d000e022800100aa050c23980f50006370c34f8dbe8007011408b80af00a21e9c001801f029204f474680bd0199000e0a18475008a000402a87a7006a03d431c830d015e11ac0018051004a05c4724808113520eb425e8c60804b050c18680af08d6000c239800100aa1e9c085803508ae) (q (ReplayFast.packedGroup 6 0x26f402383b500d226aa007c01300520a4c01f8109007a002c00f83d50f3a00ac042802f075a318437a80530686003a015c03d0016007c1a1838b034a1eb44df4029802600f4005801f007e042427e834301ea00d4014823505360e2c31c81a51f0e1eb47bf866502c226fa014c01301ea016401f81090052013410c40298026021402c803d0016007c01f810909fa03d401a802900723f747ea863500ba05840d5802b134900e60098059007a002c00f803f021213f407a826d239e1ab40a88fbc8067238401981848053004c07a803d010a097c005801f007e042427e8029239e1a9c35880390172017c0a88fbe80bf0c340b681511c5633bc20940398172004c0a88fbf1f861cac8a78fc08053004c01e800b003e00fc08484fd01ea01647ee800106863e6c14c8085004200e412b81f1041237ec7a88dbf0052013c03e4039807a000401c8f1c80b30c3402c81e480330d0c00c40598026034c2fe8058805f00f40b6802e80b30c340f2801300b216e42d885bb007a002c00f803f021213f401080f5006a05448e78fdd1faa18d402e816106de282202ec013007a00d407a800b003e00fc08484fd1faa18e40428fdd06860f543ce83ad18c21bd43a3889f20364a040294059802600f4005801f007e042427e80f504fa05448e780011fb9014e01e800b00be007a01fc03d0016007c1ea81a90026014c010803d0016007c07a803500b2282431a8403007d01661ea805300160174009805901710176009803d003e03d48e782e304d63f7402cc07b0f39014e009803d0016007c07a804d0152473c171826b1f763424159403f802603d48e782e304d601647ee4021807a002c00f803f021200840818053012a027c02cc013007a03d48e782e3000209ac7ea405387aa00f40058059010a014c035405980260ecc01e800b003e03d414d804700b1014e009803d0766002c00f80f500a6011c14c81a5135623840194053807a0172015c013075600ac48d8032804318cc03080211822004c186877107aa00fc084879d02da040c09c4021802600f4005801f034a00d407a8635137a004c01e805300c200d407a8639010a18cc1d68c610dea002c1ea803d004200cc035402180261c3c01e800b003e06941d980f5135a0614163813500410186009803d006a03d431c80850c66002c00f8061035a058402f4061802600f401a80f50c6a0176005801f00b306944de4053807a002c00f8817103220544088835113e06ac02981a5044223844c74053802600f4005801f01ea00fc084834301ee1ab41bc86f5087205343a34047802600f4005801f068603d41158034807f00fc01e800b003e043438984fd07660d0c02383dd00a620c2023c03d0016007c1d9835d086e206c42e810d09fa1c4c030403f87b2004c389803d0016007c27e83b3068603d401a803f0a46149c294852b088203ec42c885f10ae22cc40e889f1a2e01c421b81270e8a0dcc15f8611036e0bea01fc01301ea00f4005801f034a016414d8085021a1c4c27e8343006a00fc35386a90e8a227c45081ab10ae20ac0234059802603d401e800b003e043438984fd06861ab43a2889f00a7215c030403f802603d401e800b003e069414d8085021a1c4c27e8343006a00fc0f681ab102e206c40a882b10ba227c3a286b1008f011c22c851b1d39011e04e87b1131d00fe01e800b003e043438984fd076600fc21b881b10ba018201fc013036a00f4005801f021a1c4c27e834301ea00d41b182bf057a018442c88571166189c44f8d17024e1d141b9861105f5002e009807f007e011c07780f50102002c04280c905ea263c2bb829b012e265c1a887dd00ee02ec0298109017e09344ca400b861a004c1ea807f00ba0e4c10b823100260c341c983d500ba085c0778047131e020403f801501ea00f401a82a300160cec3e488c31166345c4d28099027201e400980f5007a00d44c787c9118622cc68b89a502fe1d2c1c482bd054a01d41224047861a004c02c81a100fe0f5402e8015007e03bc1c9821700c602140238293002600f407a810f02a202641d681af0002413a023c01307aa017400a8081034201640318085071a03d401e803507ba1eb44198837106a042445987b70f6a345c4de8151075a473c0508047135e31843878c2480c7004c07a803d006a0a6c21288370f6e0544193405983420164031408187aa0174077826880ff004c040807f00ba0f5407780f501560684142408180260c3404c807f07aa0174077839301ea09a40d0812d135606142428151002603d433891cf0d72224480d928118b2042405089ae80ff004c186805d01de0e4c07a803d006a263c4d38993053219c496e88c31166345c4d28099025a077424291cf097101a611689ae80bb01740d0806880eb0544000405d802603d401e803507aa03bc1c981a70156345c45e87bb116e204c45888150aa6240c01f898f076e01644ca8493067e1be414680e1010a0a4c14383d1045a0a8c15e82a124c24a9c08480df03860174082886b06161c240ec8dcd00ce06c201fc0ef00ea068401f807980b2265201fc01301ea00f401a83d501de01d41c9803f034e02ac68b88bd0f7622c440a8553076e442c05b828d01c20a4c14387cd039208b4384813b00f2466c151403f861a004c03a81a107aa03bc1c980f504d2085c0a88059132a) (ReplayFast.packedGroup 5 0x62a00dc0190ee20052003c1090026008400c800b01ea054405089b113fa473c38787c9118a1ed4003802306621d0437a8378800f0c34009800b1362006400d80990042054405089fd01ea473c01e8393027200042bb8089006a001c31c89c7075a318437a8b75066e0ca44f6400782a20004003847080370064005803d01de00840a880a113fa1dc4387801a8043004c186839300321dc410b4019802600f401a8027004200a40ac8a430aa603d431a801d003e05b401589fb0df20d040078019062500ae0138021007a005c00e809b003d00a601380210052290c1d18b0f004e008404a80108053004c186802701ea00f401a8029141600ac4d3853d116e1ed4010801d02da007c19e8139044e025427991cf00e61d12015c027007a00d42a980212266005c06f895113f500a6009830d004e03d401e8021006a14e44d3853d11721edc1138013004e03d401e80350aa618d4010801d003e473c4a980a505260112013c021004e055c1b08013007a008400e801f03be009c38e810909fa1c24103873902ae03d403783050cca02dc01482391c12012c11d4029802600f405b8665060a01b470440278026008410387390796055c01e803501ea009c03783050cca02dc0ff8029134a279c504806d02fa0e5c32b822517a21fdc8aa8ab313f100a6009803d016e00d407a92911c1222e421d87b7052e02e4193402781ae0082012c9a5033e26f2010c00b143200840128021007a07bc03540218026002c01e803501ea285c01089990a7a22e43db80290092004c01e803501ea002c50b863505c6254c341897f052604240138083011a0152014c0130016285c07a803d006a18d4014897f072600ac8e7802d0002019c02a402d802600c47ee402b801600a4043897e8053002c0c780218026002c06c803d01de007c007803501ea285c31a88e113da024c0328019806e473a007c4f303ba0b8a005c03d0016007c01481a5137a004c00c800f018203d401e80350c6a345c80e89528033004c07a803d0016007c0078103021203048e7801900420a6c14c80850056282c11689e88057004c07a829b010a0a6400780c1004200ac09085fb0bf21f942eb89d88057004c07a829b010a00a400780c1239e00f405481030016007c01a802b026e00047e381a5035618d401989a48057004c05480b11f9500a600980f5007a002c00f800f0206042406091cf00320f540d289bf01fa06ea007c30d02da04e401e800b003e0d0c01f81090052069402c84fd00420f5400781610056004c01e830505720994332801301ea3e747ea81f7041e080c8e78f531b823c7c02781db005a34fa015c2930042))) (q (ReplayFast.packedGroup 3 0x5c8d2913301ea473c084870d003a007c01a86350aa603c402a8009135a3bbc04880051ca1001e081801300a200f4001801d003e03d417191cf033a023c68480c48007004c0058109007a001c00f816d033a040c108822904d6003c001400b807a002c00a8999000e003400f401580260c3401e8007003e00643b880f511c2024c00a86bf0086473a006c19f1361001e0098019001600f401a80f5000e00344cc801b0042285c7dc853c8043004c186801b007a00d40058007001a26642aa80210726006407a809902721c340a880010d06473c92483471186231437a87d70f6a31841688243070e0eb44f682dd00ae) (q (ReplayFast.packedGroup 2 0x7ec106805b007500060038109000600643b8803d000200140258010800b004c01e8003003a007c00c803501ea0014020855301e22652002c003007a0074012801e8003004c07a91cf000e042400c8003007a007400f8017000227e44de834107490006009803d000600643b88007002214e400083a1228a) (ReplayFast.packedGroup 0 0x920c34001800102b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35853 : (runProg 6 (evenMask 217) (s35853,get4 s35853 0) p35853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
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
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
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
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35853 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3534,Z7849,(R u1 Z3 1)⟩,⟨(R u84 Z1025 84),(R (R Z4840 u8 8) u72 72),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z6154,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,⟨(R u113 Z2612 113),Z7020,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3811,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1190,Z5043,Z1190,Z1190⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6398 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2817,Z7240,Z2817,Z2817⟩⟩,⟨⟨(R u106 Z505 106),Z4118,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨(R u60 Z2261 60),Z6622,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u106 Z2989 106),Z7515,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4741 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5974,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2420 109),Z6772,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,Z7669,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3586,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1041 84),(R (R Z4864 u8 8) u72 72),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1836,Z6212,Z1836,Z1836⟩,⟨(R Z2675 u124 124),Z7087,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z270 u8 8),Z3859,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5117,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u103 Z2064 103),Z6442,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2843,Z7314,Z2843,Z2843⟩⟩,⟨⟨Z548,Z4318,Z548,Z548⟩,⟨Z1404,Z5531,Z1404,Z1404⟩,⟨(R u45 Z2302 45),Z6656,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3047 u124 124),Z7548,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4763 u8 8) u72 72),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1529 93),Z6014,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2485 u80 80),Z6825,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3314,Z7715,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z4900 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u45 Z1879 45),Z6268,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2763,Z7145,Z2763,Z2763⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3881,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1281 93),(R Z5217 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2175 106),Z6482,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2869,Z7372,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z572 16),Z4418,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1429 60),Z5645,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2323 109),(R Z6686 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7571,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4799 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z6058,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),Z6864,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3353,Z7800,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1146,Z4967,Z1146,Z1146⟩,⟨(R Z1971 u98 98),Z6358,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2782,Z7174,Z2782,Z2782⟩⟩,⟨⟨Z471,(R (R Z4013 u8 8) u72 72),Z471,Z471⟩,⟨Z1327,(R Z5258 u79 79),Z1327,Z1327⟩,⟨(R u99 Z2223 99),Z6520,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z2886,Z7494,Z2886,Z2886⟩⟩,⟨⟨Z595,Z4586,Z595,Z595⟩,⟨(R u29 Z1474 29),Z5779,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6726,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3183,Z7630,Z3183,Z3183⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4820 u8 8) u72 72),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1639,Z6106,Z1639,Z1639⟩,⟨(R u113 Z2552 113),Z6947,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3489,Z7824,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1029 84),(R (R Z4847 u8 8) u72 72),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6164,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2616 113),(R Z7030 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3820,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1196,(R Z5063 u79 79),Z1196,Z1196⟩,⟨Z2042,Z6408,Z2042,Z2042⟩,⟨Z2822,Z7267,Z2822,Z2822⟩⟩,⟨⟨Z518,Z4142,Z518,Z518⟩,⟨Z1380,Z5476,Z1380,Z1380⟩,⟨(R u106 Z2270 106),Z6630,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z2999,Z7519,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4747 u8 8) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1501 29),Z5982,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u16 Z2453 16),(R Z6778 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3293,Z7679,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3594,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R Z4871 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1849 99),Z6228,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u113 Z2708 113),Z7092,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z290,Z3863,Z290,Z290⟩,⟨Z1231,Z5143,Z1231,Z1231⟩,⟨Z2073,Z6451,Z2073,Z2073⟩,⟨Z2850,(R Z7331 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z560 u79 79),Z4350,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1409,Z5550,Z1409,Z1409⟩,⟨(R u45 Z2309 45),Z6666,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3051,Z7552,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z787 16),(R (R (R Z4769 u8 8) u72 72) u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1533 93),Z6022,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),Z6832,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,Z7720,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3672,Z88,Z88⟩,⟨Z1124,Z4907,Z1124,Z1124⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6276,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2770,Z7152,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z342 103),Z3885,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),(R Z5226 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2185 106),Z6488,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2873,Z7381,Z2873,Z2873⟩⟩,⟨⟨(R u16 Z576 16),Z4450,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u84 Z1441 84),Z5661,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2328 109),Z6694,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7581,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4803 u8 8) u72 72),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1581 93),Z6074,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z6872,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3373,Z7806,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3759,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1154,Z4992,Z1154,Z1154⟩,⟨(R Z1976 u98 98),Z6374,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2786,Z7202,Z2786,Z2786⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4034 u8 8) u72 72),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1347,(R Z5266 u79 79),Z1347,Z1347⟩,⟨(R u99 Z2230 99),(R Z6530 u64 64),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2892,Z7499,Z2892,Z2892⟩⟩,⟨⟨Z605,Z4702,Z605,Z605⟩,⟨(R u93 Z1485 93),Z5788,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6736,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3205,Z7638,Z3205,Z3205⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4825 u8 8) u72 72),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1647,Z6120,Z1647,Z1647⟩,⟨(R Z2574 u98 98),Z6956,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3496,(R Z7829 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1033 84),(R (R Z4853 u8 8) u72 72),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1818,Z6182,Z1818,Z1818⟩,⟨(R u60 Z2639 60),Z7054,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,Z5091,Z1200,Z1200⟩,⟨(R (R Z2052 u8 8) u39 39),Z6424,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2829 103),Z7285,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z529,(R Z4202 u79 79),Z529,Z529⟩,⟨Z1384,Z5501,Z1384,Z1384⟩,⟨(R u106 Z2279 106),Z6638,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u60 Z3007 60),Z7540,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4753 u8 8) u72 72),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5998,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,Z6802,Z2469,Z2469⟩,⟨Z3300,Z7685,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),(R (R Z4889 u8 8) u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u99 Z1853 99),Z6240,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2731,Z7100,Z2731,Z2731⟩⟩,⟨⟨(R Z294 u72 72),Z3873,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1238 84),Z5152,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6466,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2859,Z7340,Z2859,Z2859⟩⟩,⟨⟨(R Z564 u79 79),Z4370,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1413,Z5598,Z1413,Z1413⟩,⟨(R u109 Z2315 109),Z6674,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3060 60),(R Z7556 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z796 16),(R (R (R Z4773 u8 8) u72 72) u79 79),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1553,Z6030,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R Z6838 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3325,(R Z7726 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3691,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,(R Z4922 u79 79),Z1135,Z1135⟩,⟨(R u34 Z1935 34),Z6286,(R u34 Z1935 34),(R u34 Z1935 34)⟩,⟨Z2774,Z7158,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3978 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,(R Z5236 u79 79),Z1311,Z1311⟩,⟨Z2189,Z6504,Z2189,Z2189⟩,⟨Z2878,(R Z7387 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z580,Z4474,Z580,Z580⟩,⟨(R u84 Z1447 84),Z5693,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2333 45),Z6704,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7612,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z4809 u8 8) u72 72),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1594 93),Z6083,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),(R Z6880 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3417,(R Z7811 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3767,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1165,Z5003,Z1165,Z1165⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6382,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨Z2796,Z7208,Z2796,Z2796⟩⟩,⟨⟨Z497,(R Z4054 u79 79),Z497,Z497⟩,⟨Z1354,Z5422,Z1354,Z1354⟩,⟨Z2238,Z6606,Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z7505,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4730,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),Z5868,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),Z6748,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3211,(R Z7642 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4829 u8 8) u72 72),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1655 u80 80),Z6128,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2579 49),Z6975,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3503,Z7835,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1037 84),(R (R Z4858 u8 8) u72 72),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u34 Z1832 34),Z6192,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u84 Z2661 84),(R Z7067 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1210,Z5102,Z1210,Z1210⟩,⟨(R u103 Z2058 103),Z6432,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2833 103),Z7308,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z537,(R Z4234 u79 79),Z537,Z537⟩,⟨Z1394,Z5522,Z1394,Z1394⟩,⟨(R Z2293 u124 124),(R Z6649 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3041,Z7544,Z3041,Z3041⟩⟩,⟨⟨Z722,(R (R Z4757 u8 8) u72 72),Z722,Z722⟩,⟨(R u29 Z1509 29),Z6006,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2478,(R Z6817 u64 64),Z2478,Z2478⟩,⟨Z3310,Z7707,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3619,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1101,(R (R Z4894 u8 8) u72 72),Z1101,Z1101⟩,⟨Z1863,Z6248,Z1863,Z1863⟩,⟨Z2750,Z7111,Z2750,Z2750⟩⟩,⟨⟨Z298,Z3877,Z298,Z298⟩,⟨(R Z1251 u72 72),Z5185,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u106 Z2165 106),Z6474,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2865 u64 64),Z7346,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z568,Z4386,Z568,Z568⟩,⟨Z1419,Z5607,Z1419,Z1419⟩,⟨(R u109 Z2319 109),Z6681,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3067 60),(R Z7563 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4779 u8 8) u72 72) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z6048,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6860,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3337,(R Z7732 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,Z4955,Z1142,Z1142⟩,⟨Z1948,Z6350,Z1948,Z1948⟩,⟨Z2778,(R Z7166 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3998 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1321,(R Z5247 u79 79),Z1321,Z1321⟩,⟨(R Z2213 u35 35),Z6512,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z2882,(R Z7397 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u16 Z584 16),Z4510,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u84 Z1456 84),Z5716,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6714,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3179 u64 64),Z7624,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z936,(R (R Z4814 u8 8) u72 72),Z936,Z936⟩,⟨(R u16 Z1620 16),Z6094,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2531 49),Z6903,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,Z7820,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3795,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1180,Z5012,Z1180,Z1180⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6390,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R Z2811 u39 39),Z7230,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u106 Z501 106),Z4074,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1358,Z5439,Z1358,Z1358⟩,⟨Z2249,Z6614,Z2249,Z2249⟩,⟨(R u60 Z2959 60),Z7509,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4737 u8 8) u72 72),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1493 93),Z5958,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z6759,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),Z7664,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4836 u8 8) u72 72),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u42 42),Z6144,(R (R u34 (R Z1733 u33 33) 34) u42 42),(R (R u34 (R Z1733 u33 33) 34) u42 42)⟩,⟨(R u113 Z2602 113),Z7011,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3528,(R Z7845 u64 64),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3536,(R Z7850 u64 64),(R u1 Z4 1)⟩,⟨(R u84 Z1026 84),(R (R Z4843 u8 8) u72 72),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6156,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7027,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩⟩,⟨⟨Z182,Z3813,Z182,Z182⟩,⟨Z1191,Z5046,Z1191,Z1191⟩,⟨(R u103 Z2027 103),(R Z6400 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2819 103),Z7241,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z506,(R Z4122 u79 79),Z506,Z506⟩,⟨Z1369,Z5464,Z1369,Z1369⟩,⟨(R u60 Z2262 60),Z6624,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u106 Z2991 106),Z7516,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4742 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5976,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6774,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3260,Z7670,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1042,(R (R Z4866 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1837,Z6214,Z1837,Z1837⟩,⟨Z2681,Z7088,Z2681,Z2681⟩⟩,⟨⟨Z281,Z3860,Z281,Z281⟩,⟨(R (R Z1226 u8 8) u20 20),Z5128,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2067,Z6444,Z2067,Z2067⟩,⟨Z2844,Z7316,Z2844,Z2844⟩⟩,⟨⟨Z554,Z4322,Z554,Z554⟩,⟨Z1406,Z5546,Z1406,Z1406⟩,⟨(R u45 Z2303 45),Z6658,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3048 u124 124),Z7549,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4764 u8 8) u72 72),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1530 93),Z6016,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2486 u80 80),Z6826,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3315 u124 124),Z7716,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1117,(R (R Z4903 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6270,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2764,Z7146,Z2764,Z2764⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3882,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),(R Z5222 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2178 106),Z6484,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2870,Z7375,Z2870,Z2870⟩⟩,⟨⟨Z573,Z4422,Z573,Z573⟩,⟨(R u60 Z1432 60),Z5648,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2324 109),(R Z6688 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7575,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z883,(R (R Z4800 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1568 29),Z6060,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z6865,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3355,Z7801,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3729,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1147,Z4979,Z1147,Z1147⟩,⟨(R Z1972 u98 98),Z6360,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2783,Z7181,Z2783,Z2783⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4014 u8 8) u72 72),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1329,(R Z5259 u79 79),Z1329,Z1329⟩,⟨(R u99 Z2224 99),Z6524,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z2888,Z7495,Z2888,Z2888⟩⟩,⟨⟨Z599,Z4606,Z599,Z599⟩,⟨(R u29 Z1477 29),Z5781,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6728,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3195,(R Z7631 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4821 u8 8) u72 72),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1641,Z6108,Z1641,Z1641⟩,⟨(R u113 Z2553 113),Z6948,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3491,Z7825,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1030 84),(R (R Z4848 u8 8) u72 72),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z6168 u64 64),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7033 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩⟩,⟨⟨Z194,Z3821,Z194,Z194⟩,⟨Z1197,(R Z5064 u79 79),Z1197,Z1197⟩,⟨Z2044,Z6418,Z2044,Z2044⟩,⟨(R u103 Z2823 103),(R Z7271 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z519,Z4182,Z519,Z519⟩,⟨Z1381,Z5477,Z1381,Z1381⟩,⟨(R u106 Z2272 106),Z6632,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u60 Z3000 60),Z7520,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z696,(R (R Z4749 u8 8) u72 72),Z696,Z696⟩,⟨(R u29 Z1502 29),Z5984,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2456 u64 64),Z6794,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3294,Z7680,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z4872 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1850 99),(R Z6230 u64 64),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u113 Z2713 113),Z7093,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z291,Z3864,Z291,Z291⟩,⟨(R u84 Z1232 84),Z5144,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2082 u72 72),Z6452,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2852,Z7332,Z2852,Z2852⟩⟩,⟨⟨(R Z561 u79 79),Z4354,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1410,Z5557,Z1410,Z1410⟩,⟨(R u45 Z2310 45),Z6668,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u60 Z3054 60),Z7553,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 Z789 16),(R (R (R Z4770 u8 8) u72 72) u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1534 93),Z6024,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2494 49),Z6833,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3319,Z7721,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z4910,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6278,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2771,Z7153,Z2771,Z2771⟩⟩,⟨⟨(R u103 Z345 103),Z3886,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1304,(R Z5230 u79 79),Z1304,Z1304⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z6490 u64 64),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2874,(R Z7382 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u16 Z577 16),Z4454,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1442,Z5666,Z1442,Z1442⟩,⟨Z2329,Z6696,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7587 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z4804 u8 8) u72 72),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1583 93),Z6078,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),(R Z6873 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3382,(R Z7807 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6376,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨Z2787,Z7203,Z2787,Z2787⟩⟩,⟨⟨Z491,(R (R Z4042 u8 8) u72 72),Z491,Z491⟩,⟨Z1348,(R Z5272 u79 79),Z1348,Z1348⟩,⟨(R u99 Z2232 99),(R Z6532 u64 64),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u113 Z2921 113),(R Z7500 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z606,Z4706,Z606,Z606⟩,⟨(R u93 Z1486 93),Z5807,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),Z6743,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3207,Z7639,Z3207,Z3207⟩⟩,⟨⟨Z979,(R (R Z4826 u8 8) u72 72),Z979,Z979⟩,⟨Z1650,Z6122,Z1650,Z1650⟩,⟨Z2575,Z6964,Z2575,Z2575⟩,⟨Z3498,Z7830,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1034 84),(R (R Z4854 u8 8) u72 72),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u34 Z1829 34),Z6184,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u60 Z2645 60),Z7055,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z5092,Z1201,Z1201⟩,⟨(R (R Z2053 u8 8) u39 39),Z6426,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R u103 Z2830 103),(R Z7289 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z531,(R Z4206 u79 79),Z531,Z531⟩,⟨Z1385,Z5510,Z1385,Z1385⟩,⟨(R u106 Z2281 106),Z6640,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u60 Z3009 60),Z7541,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4754 u8 8) u72 72),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z6000,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2472,(R Z6805 u64 64),Z2472,Z2472⟩,⟨Z3304,(R Z7686 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3615,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1091,(R (R Z4890 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u99 Z1854 99),Z6242,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2734,Z7102,Z2734,Z2734⟩⟩,⟨⟨(R Z295 u72 72),Z3874,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u84 Z1240 84),Z5153,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2121 109),Z6468,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2861 u64 64),Z7341,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z565,Z4374,Z565,Z565⟩,⟨Z1414,Z5599,Z1414,Z1414⟩,⟨(R u109 Z2316 109),Z6676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3061 60),Z7558,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4774 u8 8) u72 72) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z6034,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2507 113),Z6856,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,(R Z7729 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1137,(R Z4926 u79 79),Z1137,Z1137⟩,⟨(R u34 Z1936 34),Z6288,(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨Z2775,Z7163,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z3982 u8 8) u72 72) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R Z5238 u79 79),Z1315,Z1315⟩,⟨Z2199,Z6506,Z2199,Z2199⟩,⟨Z2879,Z7390,Z2879,Z2879⟩⟩,⟨⟨Z581,Z4494,Z581,Z581⟩,⟨(R u84 Z1450 84),Z5700,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2337 45),(R Z6708 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7613,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4811 u8 8) u72 72),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1604 u79 79),Z6084,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 (R u34 Z2528 34) 49),(R Z6882 u64 64),(R u49 (R u34 Z2528 34) 49),(R u49 (R u34 Z2528 34) 49)⟩,⟨Z3422,Z7813,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3774,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6384,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R Z2808 u39 39),Z7209,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u106 Z498 106),Z4062,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1355,Z5427,Z1355,Z1355⟩,⟨Z2242,Z6608,Z2242,Z2242⟩,⟨Z2942,Z7506,Z2942,Z2942⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4733 u8 8) u72 72),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),Z5907,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),Z6753,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3232 u64 64),Z7660,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4832 u8 8) u72 72),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1656 u80 80),Z6138,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2586 49),Z6979,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3505,Z7840,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1038 84),(R (R Z4859 u8 8) u72 72),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u34 Z1833 34),Z6202,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u84 Z2667 84),Z7082,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z244,Z3842,Z244,Z244⟩,⟨Z1216,Z5104,Z1216,Z1216⟩,⟨(R u103 Z2059 103),Z6434,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2835,Z7309,Z2835,Z2835⟩⟩,⟨⟨Z541,(R Z4246 u79 79),Z541,Z541⟩,⟨Z1395,Z5523,Z1395,Z1395⟩,⟨(R u45 Z2297 45),(R Z6650 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3043,(R Z7545 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4758 u8 8) u72 72),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1510 29),Z6008,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2482,Z6821,Z2482,Z2482⟩,⟨(R Z3311 u124 124),Z7712,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,(R (R Z4896 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1864,Z6252,Z1864,Z1864⟩,⟨Z2754,Z7116,Z2754,Z2754⟩⟩,⟨⟨(R Z299 u72 72),Z3878,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1254,(R Z5209 u79 79),Z1254,Z1254⟩,⟨(R u106 Z2166 106),Z6476,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2866 u64 64),Z7349,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z569,Z4402,Z569,Z569⟩,⟨(R u60 Z1420 60),Z5612,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),Z6682,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3068 60),(R Z7565 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4780 u8 8) u72 72) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z6050,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6861,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3339,Z7797,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1143,Z4957,Z1143,Z1143⟩,⟨Z1954,Z6352,Z1954,Z1954⟩,⟨Z2779,(R Z7169 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4002 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1322,(R Z5253 u79 79),Z1322,Z1322⟩,⟨(R Z2214 u35 35),Z6514,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z2883,Z7489,Z2883,Z2883⟩⟩,⟨⟨Z585,Z4554,Z585,Z585⟩,⟨(R Z1462 u124 124),Z5748,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2357 109),Z6715,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),Z7625,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4815 u8 8) u72 72),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1623 16),(R Z6098 u64 64),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 (R u34 Z2532 34) 49),Z6914,(R u49 (R u34 Z2532 34) 49),(R u49 (R u34 Z2532 34) 49)⟩,⟨Z3460,Z7821,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3799,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1181,Z5017,Z1181,Z1181⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6392,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R Z2812 u39 39),Z7233,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z502,Z4082,Z502,Z502⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨(R u60 Z2250 60),Z6616,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z2961 60),Z7510,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z618,(R (R Z4738 u8 8) u72 72),Z618,Z618⟩,⟨(R u93 Z1494 93),Z5962,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6763 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3237,Z7665,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4837 u8 8) u72 72),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u42 42),Z6146,(R (R u34 (R Z1734 u33 33) 34) u42 42),(R (R u34 (R Z1734 u33 33) 34) u42 42)⟩,⟨(R u113 Z2603 113),Z7016,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3530,Z7846,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3540,(R Z7851 u64 64),(R u1 Z5 1)⟩,⟨(R u84 Z1027 84),(R (R Z4844 u8 8) u72 72),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6158,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 Z2614 113),Z7028,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3816,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1193,(R Z5058 u79 79),Z1193,Z1193⟩,⟨Z2030,Z6402,Z2030,Z2030⟩,⟨Z2820,Z7243,Z2820,Z2820⟩⟩,⟨⟨Z512,Z4130,Z512,Z512⟩,⟨Z1370,Z5468,Z1370,Z1370⟩,⟨(R Z2264 u42 42),(R Z6626 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u106 Z2992 106),Z7517,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4745 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5978,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z6775,Z2435,Z2435⟩,⟨Z3261,Z7671,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3591,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u29 Z1044 29),(R (R Z4867 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,Z6218,Z1838,Z1838⟩,⟨(R u49 Z2682 49),Z7089,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z282,Z3861,Z282,Z282⟩,⟨(R u84 Z1228 84),Z5138,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2068,(R Z6448 u64 64),Z2068,Z2068⟩,⟨Z2846,Z7318,Z2846,Z2846⟩⟩,⟨⟨Z558,Z4330,Z558,Z558⟩,⟨Z1407,Z5547,Z1407,Z1407⟩,⟨(R u45 Z2305 45),Z6660,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3049 u124 124),Z7550,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4766 u8 8) u72 72),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1531 93),Z6018,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2487 u80 80),(R Z6828 u64 64),(R Z2487 u80 80),(R Z2487 u80 80)⟩,⟨(R Z3316 u124 124),(R Z7717 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1119,(R Z4904 u79 79),Z1119,Z1119⟩,⟨(R u109 Z1905 109),Z6272,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2768,Z7147,Z2768,Z2768⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3883,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),(R Z5223 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z6485,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨Z2871,(R Z7376 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z574,Z4434,Z574,Z574⟩,⟨(R Z1434 u20 20),Z5653,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2325 109),Z6690,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7576,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4801 u8 8) u72 72),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1569 29),Z6070,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z6868 u64 64),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3357,(R Z7802 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1148,Z4980,Z1148,Z1148⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨Z2784,Z7183,Z2784,Z2784⟩⟩,⟨⟨Z486,(R (R Z4026 u8 8) u72 72),Z486,Z486⟩,⟨Z1330,(R Z5263 u79 79),Z1330,Z1330⟩,⟨Z2225,Z6525,Z2225,Z2225⟩,⟨Z2889,Z7497,Z2889,Z2889⟩⟩,⟨⟨Z600,Z4614,Z600,Z600⟩,⟨(R u29 Z1483 29),Z5782,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6734,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3199,Z7636,Z3199,Z3199⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4822 u8 8) u72 72),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1643,Z6114,Z1643,Z1643⟩,⟨(R u113 Z2555 113),Z6952,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,(R Z7826 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1031 84),(R (R Z4849 u8 8) u72 72),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6170,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2628,Z7034,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1198,(R Z5068 u79 79),Z1198,Z1198⟩,⟨Z2047,Z6420,Z2047,Z2047⟩,⟨(R u103 Z2827 103),Z7272,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z522,(R Z4194 u79 79),Z522,Z522⟩,⟨Z1382,Z5480,Z1382,Z1382⟩,⟨Z2273,Z6634,Z2273,Z2273⟩,⟨(R u60 Z3005 60),(R Z7521 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z714,(R (R Z4750 u8 8) u72 72),Z714,Z714⟩,⟨(R u29 Z1503 29),Z5986,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2466,Z6795,Z2466,Z2466⟩,⟨Z3298,Z7683,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),(R (R Z4874 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1851 99),(R Z6232 u64 64),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2714 113),(R Z7094 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z292,Z3866,Z292,Z292⟩,⟨(R u84 Z1234 84),Z5146,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6462,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2853,Z7335,Z2853,Z2853⟩⟩,⟨⟨Z562,Z4362,Z562,Z562⟩,⟨Z1411,Z5587,Z1411,Z1411⟩,⟨(R u109 Z2313 109),(R Z6670 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3055 60),Z7554,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4771 u8 8) u72 72) u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1535 93),(R Z6026 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2495 49),Z6834,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3320,Z7724,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3677,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,Z4911,Z1133,Z1133⟩,⟨(R u109 Z1917 109),Z6280,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2772,Z7154,Z2772,Z2772⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z3973 u8 8) u72 72),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1307,(R Z5231 u79 79),Z1307,Z1307⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z6492 u64 64),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2875,Z7383,Z2875,Z2875⟩⟩,⟨⟨(R u16 Z578 16),Z4462,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u84 Z1444 84),Z5667,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2331 45),(R Z6698 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7605,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z4807 u8 8) u72 72),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),Z6080,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 (R u34 Z2525 34) 49),Z6876,(R u49 (R u34 Z2525 34) 49),(R u49 (R u34 Z2525 34) 49)⟩,⟨Z3385,Z7809,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z150,Z3763,Z150,Z150⟩,⟨Z1158,Z4997,Z1158,Z1158⟩,⟨(R u103 Z2006 103),Z6378,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2789,Z7204,Z2789,Z2789⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z4046 u8 8) u72 72),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1349,(R Z5298 u79 79),Z1349,Z1349⟩,⟨(R u99 Z2233 99),Z6602,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u113 Z2927 113),Z7501,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z607,Z4714,Z607,Z607⟩,⟨(R u93 Z1487 93),Z5809,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),Z6744,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3208,Z7640,Z3208,Z3208⟩⟩,⟨⟨Z988,(R (R Z4827 u8 8) u72 72),Z988,Z988⟩,⟨(R Z1653 u80 80),Z6124,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2576 49),Z6971,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3500,(R Z7831 u64 64),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),(R (R Z4855 u8 8) u72 72),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u34 Z1830 34),Z6186,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R Z2651 u20 20),Z7063,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3828,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,Z5093,Z1203,Z1203⟩,⟨(R (R Z2055 u8 8) u39 39),Z6428,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2831,(R Z7291 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z533,(R Z4210 u79 79),Z533,Z533⟩,⟨Z1389,Z5512,Z1389,Z1389⟩,⟨(R u106 Z2283 106),Z6644,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3018,Z7542,Z3018,Z3018⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4755 u8 8) u72 72),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1507 29),Z6002,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2473,Z6806,Z2473,Z2473⟩,⟨Z3305,Z7705,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z4892 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1861,Z6244,Z1861,Z1861⟩,⟨Z2748,(R Z7106 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R Z296 u72 72),Z3875,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1242,Z5155,Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6470,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2862 u64 64),(R Z7342 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z566 16),Z4378,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1416,Z5603,Z1416,Z1416⟩,⟨(R u109 Z2317 109),Z6678,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3062 60),Z7559,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4775 u8 8) u72 72) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z6038,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2508 113),Z6857,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3333,Z7730,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1139,(R Z4927 u79 79),Z1139,Z1139⟩,⟨(R u34 Z1937 34),(R Z6290 u64 64),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2776,Z7164,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3990 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R Z5245 u79 79),Z1316,Z1316⟩,⟨(R Z2210 u35 35),Z6508,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z2880,Z7393,Z2880,Z2880⟩⟩,⟨⟨(R u16 Z582 16),Z4498,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1451,Z5708,Z1451,Z1451⟩,⟨(R u45 Z2338 45),(R Z6710 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7614,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z927,(R (R Z4812 u8 8) u72 72),Z927,Z927⟩,⟨Z1606,Z6086,Z1606,Z1606⟩,⟨(R u49 Z2529 49),Z6896,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3427,Z7818,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3793,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1170,Z5010,Z1170,Z1170⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6386,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2809,Z7212,Z2809,Z2809⟩⟩,⟨⟨Z499,Z4066,Z499,Z499⟩,⟨Z1356,Z5432,Z1356,Z1356⟩,⟨Z2247,Z6610,Z2247,Z2247⟩,⟨Z2946,Z7507,Z2946,Z2946⟩⟩,⟨⟨Z615,(R (R (R Z4734 u8 8) u72 72) u79 79),Z615,Z615⟩,⟨(R u93 Z1491 93),Z5935,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),Z6756,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3233 u64 64),Z7662,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1657 u80 80),Z6140,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2588 49),Z6985,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3506,Z7843,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1039 84),(R (R Z4862 u8 8) u72 72),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u34 Z1834 34),Z6206,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u84 Z2670 84),Z7083,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R (R Z1222 u8 8) u20 20),Z5105,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u103 Z2061 103),Z6438,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2840,Z7312,Z2840,Z2840⟩⟩,⟨⟨Z546,(R Z4250 u79 79),Z546,Z546⟩,⟨Z1396,Z5526,Z1396,Z1396⟩,⟨(R u45 Z2298 45),(R Z6652 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3044,Z7546,Z3044,Z3044⟩⟩,⟨⟨Z750,(R (R Z4759 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1527 93),Z6010,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2483 u80 80),Z6822,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R Z3312 u124 124),Z7713,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R (R Z4897 u8 8) u72 72),Z1108,Z1108⟩,⟨(R Z1870 u98 98),Z6262,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2757,(R Z7117 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z300,Z3879,Z300,Z300⟩,⟨(R u29 Z1255 29),(R Z5211 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2172 106),Z6478,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2867,Z7351,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z570 16),Z4406,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1423 60),Z5621,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),Z6683,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3072 60),Z7567,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4782 u8 8) u72 72) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z6054,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2514 113),(R Z6862 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3351,Z7798,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3722,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1144,Z4961,Z1144,Z1144⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨Z2780,(R Z7171 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z455,(R (R Z4006 u8 8) u72 72),Z455,Z455⟩,⟨Z1323,(R Z5254 u79 79),Z1323,Z1323⟩,⟨(R u99 Z2217 99),Z6516,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z2884,Z7490,Z2884,Z2884⟩⟩,⟨⟨Z593,Z4570,Z593,Z593⟩,⟨(R u29 Z1469 29),Z5757,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z6720,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),(R Z7626 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4816 u8 8) u72 72),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1628 u64 64),(R Z6100 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),Z6927,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3465,(R Z7822 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z176,Z3800,Z176,Z176⟩,⟨Z1184,Z5027,Z1184,Z1184⟩,⟨(R u103 Z2019 103),Z6394,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2813 u39 39),Z7235,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u106 Z503 106),Z4106,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1360,Z5445,Z1360,Z1360⟩,⟨(R u60 Z2252 60),Z6618,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R Z2971 u42 42),(R Z7511 u64 64),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4739 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z5966,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6768,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3242,Z7667,Z3242,Z3242⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4838 u8 8) u72 72),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u34 (R Z1735 u33 33) 34),Z6148,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7017,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3531,(R Z7847 u64 64),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,(R Z7852 u64 64),(R u1 Z8 1)⟩,⟨(R u84 Z1028 84),(R (R Z4845 u8 8) u72 72),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u99 Z1799 99),Z6162,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),Z7029,(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3818,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1195,(R Z5059 u79 79),Z1195,Z1195⟩,⟨Z2041,Z6404,Z2041,Z2041⟩,⟨(R u103 Z2821 103),(R Z7247 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z513,Z4134,Z513,Z513⟩,⟨Z1375,Z5469,Z1375,Z1375⟩,⟨(R u106 Z2269 106),(R Z6628 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z2994 u124 124),Z7518,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4746 u8 8) u72 72),Z671,Z671⟩,⟨Z1500,Z5980,Z1500,Z1500⟩,⟨(R u16 Z2450 16),Z6777,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3263,(R Z7672 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z35,Z35⟩,⟨(R u93 Z1070 93),(R (R Z4870 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1843 u35 35),Z6222,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2705,Z7091,Z2705,Z2705⟩⟩,⟨⟨Z283,Z3862,Z283,Z283⟩,⟨Z1229,Z5139,Z1229,Z1229⟩,⟨Z2070,Z6450,Z2070,Z2070⟩,⟨Z2847,Z7320,Z2847,Z2847⟩⟩,⟨⟨(R Z559 u79 79),Z4334,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1408,Z5549,Z1408,Z1408⟩,⟨(R u45 Z2306 45),Z6664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3050 u124 124),(R Z7551 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4767 u8 8) u72 72),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1532 93),Z6020,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2490 49),Z6831,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3317,Z7719,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3656,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1120,Z4906,Z1120,Z1120⟩,⟨(R u109 Z1906 109),Z6274,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2769,Z7148,Z2769,Z2769⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3884,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1293 93),(R Z5224 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 (R Z2184 u98 98) 106),Z6486,(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2872,Z7377,Z2872,Z2872⟩⟩,⟨⟨Z575,Z4446,Z575,Z575⟩,⟨Z1440,Z5658,Z1440,Z1440⟩,⟨(R u109 Z2326 109),Z6692,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7577 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4802 u8 8) u72 72),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1580 93),Z6072,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6869,Z2522,Z2522⟩,⟨Z3359,Z7803,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3758,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1149,Z4991,Z1149,Z1149⟩,⟨(R Z1975 u98 98),Z6372,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2785,(R Z7187 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z488,(R (R Z4030 u8 8) u72 72),Z488,Z488⟩,⟨Z1341,(R Z5264 u79 79),Z1341,Z1341⟩,⟨(R u99 Z2229 99),Z6528,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2891,Z7498,Z2891,Z2891⟩⟩,⟨⟨Z601,Z4686,Z601,Z601⟩,⟨(R u93 Z1484 93),Z5784,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6735,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3202,Z7637,Z3202,Z3202⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4824 u8 8) u72 72),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1645,Z6118,Z1645,Z1645⟩,⟨(R u113 Z2557 113),Z6953,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,Z7828,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3563,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u84 Z1032 84),(R (R Z4850 u8 8) u72 72),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6178,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u60 Z2633 60),(R Z7036 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3825,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1199,(R Z5071 u79 79),Z1199,Z1199⟩,⟨(R Z2051 u39 39),Z6422,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2828,(R Z7282 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z524,(R Z4198 u79 79),Z524,Z524⟩,⟨Z1383,Z5499,Z1383,Z1383⟩,⟨Z2275,Z6636,Z2275,Z2275⟩,⟨(R u60 Z3006 60),Z7539,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z715,(R (R (R Z4751 u8 8) u72 72) u79 79),Z715,Z715⟩,⟨(R u29 Z1504 29),Z5988,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2467,Z6798,Z2467,Z2467⟩,⟨Z3299,(R Z7684 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3613,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u93 Z1083 93),(R (R Z4875 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1852 99),Z6238,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u113 Z2720 113),Z7099,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z293,Z3868,Z293,Z293⟩,⟨Z1236,Z5148,Z1236,Z1236⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6464,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2856,Z7336,Z2856,Z2856⟩⟩,⟨⟨(R Z563 u79 79),Z4366,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1412,Z5593,Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z6672 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3056 60),Z7555,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z793 16),(R (R (R Z4772 u8 8) u72 72) u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1536 93),(R Z6028 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 (R Z2505 u33 33) 49),Z6835,(R u49 (R Z2505 u33 33) 49),(R u49 (R Z2505 u33 33) 49)⟩,⟨Z3321,Z7725,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3690,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,Z4916,Z1134,Z1134⟩,⟨Z1924,Z6284,Z1924,Z1924⟩,⟨Z2773,(R Z7157 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z406,(R (R Z3974 u8 8) u72 72),Z406,Z406⟩,⟨Z1309,(R Z5234 u79 79),Z1309,Z1309⟩,⟨(R u106 (R Z2188 u98 98) 106),Z6502,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z2877,Z7386,Z2877,Z2877⟩⟩,⟨⟨Z579,Z4466,Z579,Z579⟩,⟨Z1445,Z5671,Z1445,Z1445⟩,⟨(R u45 Z2332 45),(R Z6700 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7608,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z4808 u8 8) u72 72),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1592 93),Z6082,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),(R Z6877 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3413,Z7810,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3765,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1160,Z5002,Z1160,Z1160⟩,⟨(R u103 Z2007 103),Z6380,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2792,Z7207,Z2792,Z2792⟩⟩,⟨⟨Z496,Z4050,Z496,Z496⟩,⟨Z1353,(R Z5306 u79 79),Z1353,Z1353⟩,⟨(R u99 Z2235 99),Z6604,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2933 113),Z7504,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z611,Z4718,Z611,Z611⟩,⟨(R u93 Z1488 93),Z5864,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z6747 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,Z7641,Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4828 u8 8) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1654,Z6126,Z1654,Z1654⟩,⟨(R u49 Z2577 49),Z6974,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3501,(R Z7832 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1036 84),(R (R Z4857 u8 8) u72 72),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u34 Z1831 34),Z6188,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2660,Z7064,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1205,Z5097,Z1205,Z1205⟩,⟨(R u103 Z2057 103),Z6430,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2832 103),Z7307,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z536,(R Z4214 u79 79),Z536,Z536⟩,⟨Z1392,Z5521,Z1392,Z1392⟩,⟨Z2286,Z6648,Z2286,Z2286⟩,⟨Z3038,Z7543,Z3038,Z3038⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4756 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),Z6004,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2475,Z6814,Z2475,Z2475⟩,⟨Z3306,Z7706,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3617,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1096,(R (R Z4893 u8 8) u72 72),Z1096,Z1096⟩,⟨Z1862,Z6246,Z1862,Z1862⟩,⟨Z2749,Z7110,Z2749,Z2749⟩⟩,⟨⟨(R Z297 u72 72),Z3876,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1245 84),Z5156,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u109 Z2128 109),Z6472,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2864 u64 64),Z7345,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z567,Z4382,Z567,Z567⟩,⟨(R u60 Z1417 60),Z5606,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),Z6680,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3066 60),(R Z7560 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4778 u8 8) u72 72) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),Z6046,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6858,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3335,(R Z7731 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1140,(R Z4932 u79 79),Z1140,Z1140⟩,⟨(R u34 Z1943 34),(R Z6292 u64 64),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨Z2777,Z7165,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3994 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1318,(R Z5246 u79 79),Z1318,Z1318⟩,⟨Z2212,Z6510,Z2212,Z2212⟩,⟨Z2881,(R Z7394 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u16 Z583 16),Z4506,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u84 Z1453 84),Z5715,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2339 45),(R Z6712 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z7623,Z3158,Z3158⟩⟩,⟨⟨Z934,(R (R Z4813 u8 8) u72 72),Z934,Z934⟩,⟨(R u16 Z1612 16),Z6090,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 (R u34 Z2530 34) 49),Z6901,(R u49 (R u34 Z2530 34) 49),(R u49 (R u34 Z2530 34) 49)⟩,⟨Z3452,Z7819,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3794,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1172,Z5011,Z1172,Z1172⟩,⟨(R u103 Z2013 103),Z6388,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2810 u39 39),(R Z7214 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u106 Z500 106),Z4070,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1357,Z5434,Z1357,Z1357⟩,⟨(R u60 Z2248 60),Z6612,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z2950 60),Z7508,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4736 u8 8) u72 72),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1492 93),Z5954,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),Z6757,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),Z7663,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4834 u8 8) u72 72),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1658 u80 80),Z6142,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2590 49),Z6987,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3527,Z7844,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1040 84),(R (R Z4863 u8 8) u72 72),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1835,Z6210,Z1835,Z1835⟩,⟨(R u84 Z2673 84),Z7084,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z267,Z3858,Z267,Z267⟩,⟨(R Z1223 u20 20),Z5106,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u103 Z2062 103),Z6440,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2841,Z7313,Z2841,Z2841⟩⟩,⟨⟨Z547,Z4314,Z547,Z547⟩,⟨Z1401,Z5528,Z1401,Z1401⟩,⟨(R u45 Z2301 45),Z6654,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3046 u124 124),Z7547,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4762 u8 8) u72 72),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1528 93),Z6012,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2484 u80 80),Z6824,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R Z3313 u124 124),Z7714,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,(R (R Z4899 u8 8) u72 72),Z1111,Z1111⟩,⟨Z1871,Z6264,Z1871,Z1871⟩,⟨Z2762,(R Z7127 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R Z321 u8 8),Z3880,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1267 29),(R Z5213 u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2174 106),Z6480,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2868,(R Z7352 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z571 16),Z4414,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1426 60),Z5623,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),Z6684,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7570,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4783 u8 8) u72 72) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z6056,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2515 113),Z6863,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3352,Z7799,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1145,Z4964,Z1145,Z1145⟩,⟨Z1970,Z6356,Z1970,Z1970⟩,⟨Z2781,(R Z7172 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z459,(R (R Z4010 u8 8) u72 72),Z459,Z459⟩,⟨Z1325,(R Z5256 u79 79),Z1325,Z1325⟩,⟨(R u99 Z2220 99),Z6518,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z2885,Z7493,Z2885,Z2885⟩⟩,⟨⟨Z594,Z4574,Z594,Z594⟩,⟨(R u29 Z1473 29),Z5774,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6724,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3182 u64 64),(R Z7629 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4817 u8 8) u72 72),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1637,Z6102,Z1637,Z1637⟩,⟨(R u113 Z2550 113),(R Z6931 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,Z7823,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3803,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1186,Z5042,Z1186,Z1186⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6396,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R u103 Z2816 103),(R Z7237 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u106 Z504 106),Z4114,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1362,Z5454,Z1362,Z1362⟩,⟨(R u60 Z2259 60),Z6620,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u106 Z2978 106),Z7514,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4740 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),Z5968,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6771,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3246,Z7668,Z3246,Z3246⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4839 u8 8) u72 72),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z6150,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u113 Z2605 113),Z7019,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,(R Z7848 u64 64),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35853 ok35853)
