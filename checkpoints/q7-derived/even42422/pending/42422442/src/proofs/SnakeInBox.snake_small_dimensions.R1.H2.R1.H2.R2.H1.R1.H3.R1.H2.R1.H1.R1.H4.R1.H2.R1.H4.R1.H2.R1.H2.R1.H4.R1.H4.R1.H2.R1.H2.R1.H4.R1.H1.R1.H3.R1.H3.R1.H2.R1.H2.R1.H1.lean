import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s39780 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 828753600833699860) (lf 90117)) (node (lf 24741897609229) (lf 1144014371850010678) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147913) (lf 8264952087519248678956) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 9371954907919625748556) (lf 16040943819) (lf 16040943819))) (node (node (lf 1122313) (lf 3457357) (lf 17181212708) (lf 1122313)) (node (lf 134702322573477) (lf 136347495596099) (lf 134702322573477) (lf 134702322573477)) (node (lf 7852433429) (lf 9371765740242601426990) (lf 7852433429) (lf 7852433429)) (node (lf 1657386792662171752) (lf 1130511268005314572) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161207443) (lf 89620801191966) (lf 1044942872669454404) (lf 14161207443)) (node (lf 1548459) (lf 9371720695450234617886) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 1135006070466052148) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672183) (lf 2097307) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1581215) (lf 918828887084392492) (lf 1581215) (lf 1581215)) (node (lf 17248559293) (lf 9371954882630858309662) (lf 17248559293) (lf 17248559293)) (node (lf 6778560549) (lf 9298077853035035983936) (lf 6778560549) (lf 6778560549)) (node (lf 141304358953199) (lf 1044909887320621064) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1204363) (lf 3375405) (lf 140749837598740) (lf 1204363)) (node (lf 1062944631225090188) (lf 1135012670153392192) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 8265006130714777223212) (lf 1679437) (lf 1679437)) (node (lf 132507057873069) (lf 1135039055815114836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 3020005387) (lf 3490145) (lf 140749837746214) (lf 3020005387)) (node (lf 1499191) (lf 1135024762163740739) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 8855355985369596788782) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896691) (lf 85222083919892) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966046916740) (lf 89620801552414) (lf 98966046916740) (lf 98966046916740)) (node (lf 532541) (lf 8855247890182446678046) (lf 532541) (lf 532541)) (node (lf 15101321431) (lf 8855301946572114755638) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 138001997496390) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 24741763391493) (lf 878301994572759086) (lf 24741763391493) (lf 24741763391493)) (node (lf 97926681115941660810297348) (lf 1135007169977434152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 9371954901322555981888) (lf 7047274535) (lf 7047274535)) (node (lf 141304358904033) (lf 8560027917512914272268) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 10066984982) (lf 9463472261)) (node (lf 131403384971407) (lf 1135017065582231619) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886822541) (lf 1008900880974118956) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 9298240000213807661152) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1215988393071165446) (lf 3408241) (lf 129755526299716) (lf 1215988393071165446)) (node (lf 101717107859607) (lf 1144037459110920259) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967241) (lf 9150593962542034059310) (lf 8120967241) (lf 8120967241)) (node (lf 112434528969722038816768052) (lf 1130534359360454692) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118208171532423) (lf 1144001175226966046) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592311) (lf 8265006123018195828766) (lf 4362592311) (lf 4362592311)) (node (lf 942181) (lf 1080963973643927606) (lf 942181) (lf 942181)) (node (lf 141303956185273) (lf 1130538762775740532) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 56628003282983) (lf 1144021519413788718) (lf 56628003282983) (lf 56628003282983)) (node (lf 14430052551) (lf 1117004865827602472) (lf 14430052551) (lf 14430052551)) (node (lf 15503777959) (lf 1080973869248577608) (lf 15503777959) (lf 15503777959)) (node (lf 9482770506746634698944) (lf 1107962482066587660) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 1044917583902015510) (lf 2617368583)) (node (lf 12282388627) (lf 1117004865827602499) (lf 12282388627) (lf 12282388627)) (node (lf 1071978770662473870) (lf 9372026947921477763116) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114734831) (lf 1130512367248523272) (lf 17114734831) (lf 17114734831))) (node (node (lf 96217938911367) (lf 3219847) (lf 130857722298476) (lf 96217938911367)) (node (lf 136902151184567) (lf 864777994169024542) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827027) (lf 8855301945472603127860) (lf 1827027) (lf 1827027)) (node (lf 69827109511271) (lf 16845930564) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1269899) (lf 123151745089571) (lf 1269899) (lf 1269899)) (node (lf 17114325175) (lf 9150503881753393463326) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 9298276005921082507318) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675216444) (lf 12349145096) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57727112241189) (lf 1144021519816441908) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453641) (lf 1117024657037197352) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388489) (lf 9372062992111659581512) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211529) (lf 7305793436785970806798) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 127553281785876) (lf 155659)) (node (lf 11068532865973856059428) (lf 900827140743299136) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 7084369473998944649260) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 9372062994310682837068) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13490004101) (lf 3211601) (lf 8560181053094384680996) (lf 13490004101)) (node (lf 134702859493557) (lf 138551552344148) (lf 134702859493557) (lf 134702859493557)) (node (lf 7986667591) (lf 8265006131814288850990) (lf 7986667591) (lf 7986667591)) (node (lf 141303419363565) (lf 1130537656284774412) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 5704425491) (lf 878297595452440606) (lf 1153049061109858372) (lf 5704425491)) (node (lf 1564843) (lf 783713202218582046) (lf 1564843) (lf 1564843)) (node (lf 1024093) (lf 9298122882434240004148) (lf 1024093) (lf 1024093)) (node (lf 140204310421719) (lf 134152767889524) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15033958558) (lf 963864889196724268) (lf 15033958558) (lf 15033958558)) (node (lf 581699) (lf 9298275992726942973982) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 1080969471202066496) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099734106334) (lf 6051198665889813790732) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 1153029266679037972) (lf 7158066364012550996100)) (node (lf 1433647) (lf 918844280247222307) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 7527172396562072010796) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091621) (lf 1144052852273938516) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5167751181) (lf 3195235) (lf 13154844740) (lf 5167751181)) (node (lf 65424633159703) (lf 1144031966183538774) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120885333) (lf 963865983540953134) (lf 8120885333) (lf 8120885333)) (node (lf 16577880243) (lf 1130494776001740822) (lf 16577880243) (lf 16577880243))) (node (node (lf 2080563219) (lf 963877533244899358) (lf 2080563219) (lf 2080563219)) (node (lf 8389107765) (lf 7379517371482252951582) (lf 8389107765) (lf 8389107765)) (node (lf 17114587351) (lf 7896107283534492270646) (lf 17114587351) (lf 17114587351)) (node (lf 8121147497) (lf 127553751547984) (lf 8121147497) (lf 8121147497))) (node (node (lf 88255274414894044026257412) (lf 918841538044854318) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907571875973) (lf 1080969471201902632) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986798663) (lf 9298276011418640646208) (lf 7986798663) (lf 7986798663)) (node (lf 141304224751841) (lf 12349177868) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 135249997512726) (lf 10000375941)) (node (lf 1071961176664260774) (lf 112155823800355) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062970472097464460) (lf 1144008871808499756) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 9372081019704308629600) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 3195253) (lf 127556637229126) (lf 10671480971)) (node (lf 135801968418983) (lf 1135039060579942512) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449786155080) (lf 9298239972726016966702) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 139104933028069) (lf 16845684774) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963857191810515078) (lf 107214061027368) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228309039) (lf 9371810767442782191646) (lf 4228309039) (lf 4228309039)) (node (lf 942147) (lf 8265105215404137693238) (lf 942147) (lf 942147)) (node (lf 1121531563521933496) (lf 81372987424776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811084653856798556166) (lf 98961684193332) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 123151745450024) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642281) (lf 8265105225299742343240) (lf 66528037642281) (lf 66528037642281)) (node (lf 3187075) (lf 6051207674188580175886) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 91270471270436) (lf 4765048839)) (node (lf 1482805) (lf 1144026463994478659) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 6715425586424339398702) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 1130531058946473992) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9597722761) (lf 3441021) (lf 17181884534) (lf 9597722761)) (node (lf 136351858475188) (lf 1134993975837786142) (lf 136351858475188) (lf 136351858475188)) (node (lf 1728715) (lf 7527172400960118521908) (lf 1728715) (lf 1728715)) (node (lf 69826975260759) (lf 1007696) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 156136825651212) (lf 131952334995496) (lf 156136825651212) (lf 156136825651212)) (node (lf 1581121) (lf 1080950779504394270) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 900825484228100160) (lf 1990819) (lf 1990819)) (node (lf 139104664527069) (lf 127552476479496) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10920940888539839889416) (lf 100066497560630) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5436416069) (lf 7379481350381815316524) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664621465828) (lf 1080976068271833164) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162383) (lf 6051207677487115059220) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 17181081620) (lf 1138821)) (node (lf 11068532865973856010252) (lf 963875879145463872) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1663051) (lf 8264961094718503436332) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 1117010363385823316) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 3277145) (lf 107763280150566) (lf 2885787659)) (node (lf 134702859460757) (lf 139651063988308) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 7527172397661583638574) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837160) (lf 698140415546802196) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 696341) (lf 819741998096760862) (lf 140753326932048) (lf 696341)) (node (lf 1466523) (lf 9150368773764572102686) (lf 1466523) (lf 1466523)) (node (lf 138553499295948) (lf 9298167918430513791028) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310323383) (lf 17181376635) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 352291) (lf 1008913530458210348) (lf 352291) (lf 352291)) (node (lf 1630403) (lf 819750793317302312) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8265105220901695832128) (lf 16443547845) (lf 16443547845)) (node (lf 9408965512754617893054) (lf 666609716033650700) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 1153055654958497812) (lf 2483101701)) (node (lf 61026049777679) (lf 109956800512067) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 9150485875051465343020) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091565) (lf 9371954913417183887446) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11610988677) (lf 3342691) (lf 15839199340) (lf 11610988677)) (node (lf 11437512780695877238806) (lf 1117015860944044067) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 712777) (lf 1135002771931168814) (lf 712777) (lf 712777)) (node (lf 68727597867123) (lf 891797948437413910) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 1080971123556745246) (lf 5838921751) (lf 5838921751)) (node (lf 12953559221) (lf 8855256897381701435422) (lf 12953559221) (lf 12953559221)) (node (lf 17114587295) (lf 9371846809433940754486) (lf 17114587295) (lf 17114587295)) (node (lf 136905775554793) (lf 138005084799056) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229436549) (lf 1008901984982138926) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 1008916274136809512) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 7896125307828606435400) (lf 16577798375) (lf 16577798375)) (node (lf 141304224555201) (lf 17181016076) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221666949) (lf 3506491) (lf 1062950677196406806) (lf 13221666949)) (node (lf 1466419) (lf 963882481382768716) (lf 1466419) (lf 1466419)) (node (lf 13624729743) (lf 9298122878036193493036) (lf 13624729743) (lf 13624729743)) (node (lf 69826438324271) (lf 9372081032898448162936) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745222791) (lf 3162487) (lf 15972810832) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 1135043453861691459) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778315) (lf 9372080992216517935150) (lf 778315) (lf 778315)) (node (lf 1135043461982863588) (lf 1130531060959739942) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 7896026205551422750854) (lf 109962102112296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341871) (lf 8265042151815214858270) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 9371909859828724056118) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 6124994647185017716744) (lf 1024123) (lf 1024123))) (node (node (lf 127005875364007) (lf 1008905279020367907) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 139646433132584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807456308923179341512744) (lf 8855446071655795523656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293443) (lf 7305649321597894688782) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 107763145932836) (lf 13355786375)) (node (lf 64324987297813) (lf 117660831105108) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 7379517380278345973806) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 1130493675819008012) (lf 16040911023) (lf 16040911023))) (node (node (lf 9530605704) (lf 3359103) (lf 127555697705040) (lf 9530605704)) (node (lf 499763) (lf 7379472335485979164702) (lf 499763) (lf 499763)) (node (lf 1663131) (lf 9371846808334429126708) (lf 1663131) (lf 1663131)) (node (lf 69826975031351) (lf 15838961772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288081172555022350) (lf 810742494416699427) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 175926223028284) (lf 8265105202209998159902) (lf 175926223028284) (lf 175926223028284)) (node (lf 7315726437) (lf 9150485886046581620800) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 101164197216264) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 90068884478223274941366282) (lf 1008906378532012067) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4899512329) (lf 8855220876281263800364) (lf 4899512329) (lf 4899512329)) (node (lf 1117024664621449416) (lf 8265105227498765598796) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3408153) (lf 90169885884436) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 1062950677062189076) (lf 1138823)) (node (lf 130304812884133) (lf 1116998268757737507) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 7379562415175108132908) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1117015860944044116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 3539291) (lf 134151559610406) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 1080981571400237142) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116066455) (lf 9298059828740921819182) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753663525096) (lf 16845537300) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5704687637) (lf 900827138461597726) (lf 5704687637) (lf 5704687637)) (node (lf 2056347) (lf 7084360459103108497438) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 7379562420672666271798) (lf 6510338079) (lf 6510338079)) (node (lf 9372063017957968363702) (lf 1044942876092203076) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1400995) (lf 1135014320024813612) (lf 1400995) (lf 1400995)) (node (lf 46734412161093) (lf 918834384642424872) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 9371909865326282195008) (lf 1892455) (lf 1892455)) (node (lf 141304359002305) (lf 90169349013516) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 8560027923010472411158) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 1008916280780783688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 8265060173910305767468) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 9298276023513268551766) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 3178861) (lf 2097336) (lf 918828891447050372)) (node (lf 135802102669491) (lf 1135030262339436640) (lf 135802102669491) (lf 135802102669491)) (node (lf 794709) (lf 9150548926545760272430) (lf 794709) (lf 794709)) (node (lf 66528305913909) (lf 101166076878884) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 100615985488019) (lf 1134996726899245086) (lf 100615985488019) (lf 100615985488019)) (node (lf 16980091061) (lf 7379562407478526738462) (lf 16980091061) (lf 16980091061)) (node (lf 17248821471) (lf 9298077847537477845046) (lf 17248821471) (lf 17248821471)) (node (lf 136905775456441) (lf 1130537662458789992) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026919682161262724) (lf 1116988373153112110) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12027736550504451858498) (lf 112155823800360) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040911047) (lf 9298077857433082495048) (lf 16040911047) (lf 16040911047)) (node (lf 141303419248833) (lf 882782498147827724) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 882787995705966614) (lf 1006706695)) (node (lf 92487031301390908245950482) (lf 1008918473160097859) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122059348295822) (lf 9298167914032467279916) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507192090799) (lf 10402988040) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433743) (lf 3375481) (lf 129757942218856) (lf 1433743)) (node (lf 9076653869361651826838) (lf 1144050657881211000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 7379562419573154644020) (lf 1810643) (lf 1810643)) (node (lf 1135041812513980596) (lf 1130538757541249062) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 172041) (lf 112163272884264) (lf 172041) (lf 172041)) (node (lf 12953575583) (lf 9371846796239801221150) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 9371954895824997842998) (lf 1925351) (lf 1925351)) (node (lf 2056435) (lf 675614716265152520) (lf 2056435) (lf 2056435))) (node (node (lf 1035923583015338118) (lf 1116991674574110772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 1080987063388209192) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803303) (lf 9150666034429723279432) (lf 136905372803303) (lf 136905372803303)) (node (lf 3514795) (lf 9530114062) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 3293511) (lf 129753378816036) (lf 11208417415)) (node (lf 11363716799950764670996) (lf 131952334995540) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1089988771729391762) (lf 8264961095818015064110) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856946281) (lf 16845471756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 3473791) (lf 140753327554668) (lf 10134659219)) (node (lf 417835) (lf 8264916051025648255006) (lf 417835) (lf 417835)) (node (lf 6510321741) (lf 963869282075836468) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538391) (lf 16375832692) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12819095703) (lf 819749694678155308) (lf 12819095703) (lf 12819095703)) (node (lf 141300197744825) (lf 9371909846634584522782) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 7896125303430559924288) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902529086) (lf 8560172030501967134728) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11745452171) (lf 1080963977066709046) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 6715425585324827770924) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 9371909871923351961676) (lf 7449960491) (lf 7449960491)) (node (lf 3440925) (lf 8560027921910960783380) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 12349243412) (lf 548869)) (node (lf 59926403964941) (lf 1144014369366499382) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 8855247897879028072492) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 9150666036628746534988) (lf 16040943787) (lf 16040943787))) (node (node (lf 4899282953) (lf 3490125) (lf 891813892295540772) (lf 4899282953)) (node (lf 134702322573461) (lf 136352529055828) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 7379562416274619760686) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171728) (lf 85221547048972) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 1098986069003206724) (lf 7748434236364146507923)) (node (lf 1548443) (lf 7084333437505344225310) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 1144013269855010868) (lf 761941) (lf 761941)) (node (lf 136905775440087) (lf 2097403) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843359) (lf 918841537910636588) (lf 1843359) (lf 1843359)) (node (lf 17248559289) (lf 9150666011339979096094) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 9371864829330008408128) (lf 15906709733) (lf 15906709733)) (node (lf 141304358953151) (lf 140746615816200) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597579) (lf 3391789) (lf 7305793440084505690132) (lf 1597579)) (node (lf 1062952877763674252) (lf 1135012667535679552) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551710733) (lf 8855301941074556616748) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127639757) (lf 1144046255204073556) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5167489035) (lf 3514795) (lf 1071947978161913894) (lf 5167489035)) (node (lf 30239992635415) (lf 1135024766928781398) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 9150503890549486485550) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443662547) (lf 137998642053140) (lf 16443662547) (lf 16443662547))) (node (node (lf 98966046916740) (lf 86867056287774) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389140541) (lf 9297969747952281223198) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 9371810780636921724982) (lf 1843423) (lf 1843423)) (node (lf 2039929) (lf 1044943975603830854) (lf 2039929) (lf 2039929))) (node (node (lf 55528357437477) (lf 864786796906020910) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943859833552900) (lf 105558753935400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986864231) (lf 9150666030031676768320) (lf 7986864231) (lf 7986864231)) (node (lf 141304358904001) (lf 9002749775282748817420) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 127553416003606) (lf 10000343173)) (node (lf 131404458746023) (lf 1135017070347386952) (lf 131404458746023) (lf 131404458746023)) (node (lf 1062970472097464516) (lf 1080958476085788716) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298240007368015970476) (lf 9372026976508780085344) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1215997189164187654) (lf 3457393) (lf 130855037943876) (lf 1215997189164187654)) (node (lf 135802102669479) (lf 1144037463741677664) (lf 135802102669479) (lf 135802102669479)) (node (lf 794697) (lf 9298167915131978907694) (lf 794697) (lf 794697)) (node (lf 139104933028083) (lf 1130538757407031332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782210711) (lf 1144021518340046878) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592303) (lf 8855301933377975222302) (lf 4362592303) (lf 4362592303)) (node (lf 827459) (lf 1116992771199762486) (lf 827459) (lf 827459)) (node (lf 1153058410315284712) (lf 140753998405750) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 30239724199943) (lf 819754099167117364) (lf 30239724199943) (lf 30239724199943)) (node (lf 15503794375) (lf 1135019264605519912) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1117002666804412488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9482770504547611443392) (lf 140746884251660) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 140747555340310) (lf 4764852231)) (node (lf 16308953267) (lf 1117004870861127756) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 9298276000423524368428) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735727) (lf 85221278613512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671480967) (lf 3375485) (lf 17181802604) (lf 10671480967)) (node (lf 136902151184565) (lf 86867056066590) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827019) (lf 9150449850652492824628) (lf 1827019) (lf 1827019)) (node (lf 69827109511255) (lf 13288824902) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 156134677839884) (lf 123156241842216) (lf 156134677839884) (lf 156134677839884)) (node (lf 12819226783) (lf 9298077834343338311710) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 9372062982216054931510) (lf 1925315) (lf 1925315)) (node (lf 14020088513050138345532) (lf 107761266884616) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241161) (lf 864791194952532022) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028807) (lf 1144046255204073512) (lf 7047028807) (lf 7047028807)) (node (lf 136904835899593) (lf 9372081006510169096264) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293449) (lf 882783597659455502) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3522847) (lf 129752305074196) (lf 548875)) (node (lf 11068532857727317475340) (lf 105564055699520) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044945627757707400) (lf 7527091331768779194412) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478797) (lf 9372081008709192351820) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 109960357789828) (lf 3244369) (lf 9002902910864219226148) (lf 109960357789828)) (node (lf 101716973625493) (lf 139646433132579) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839052823) (lf 8855301942174068244526) (lf 5839052823) (lf 5839052823)) (node (lf 141303419363561) (lf 747682759824424974) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3556941843) (lf 810737553727979550) (lf 1153051260133146692) (lf 3556941843)) (node (lf 1564827) (lf 7895990176750040891422) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 9371909858729212428340) (lf 15101305037) (lf 15101305037)) (node (lf 140204310421687) (lf 138005085356148) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1335331) (lf 1008900880973791267) (lf 1335331) (lf 1335331)) (node (lf 614467) (lf 9372062969021915398174) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1116998268757901376) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099734106302) (lf 81373255860236) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1089541) (lf 3408175) (lf 8560181044298291658772) (lf 1089541)) (node (lf 25841409253391) (lf 918844280247222339) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 900814489111822380) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 8855446079352376918102) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121270128132100) (lf 3228003) (lf 13289062470) (lf 9887797121270128132100)) (node (lf 11437260579116744491030) (lf 1080987066810892384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 712789) (lf 1008901980485746734) (lf 712789) (lf 712789)) (node (lf 16309182643) (lf 10403102742) (lf 16309182643) (lf 16309182643))) (node (node (lf 2080563207) (lf 1008893184392585246) (lf 2080563207) (lf 2080563207)) (node (lf 499757) (lf 819741999237611550) (lf 499757) (lf 499757)) (node (lf 14967038111) (lf 8265042165009354391606) (lf 14967038111) (lf 14967038111)) (node (lf 8121131113) (lf 138004279394384) (lf 8121131113) (lf 8121131113))) (node (node (lf 99517413499013) (lf 95663149309998) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 1135012667535654952) (lf 125907840311429) (lf 125907840311429)) (node (lf 7986798631) (lf 9372062987713613070400) (lf 7986798631) (lf 7986798631)) (node (lf 141304224751809) (lf 9395896332) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 17181098006) (lf 11074117765)) (node (lf 1071952929991475342) (lf 112161125466188) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854107422429315212) (lf 8265105209906579554348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929839) (lf 9298276037806919712880) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745222795) (lf 3228021) (lf 17181491270) (lf 11745222795)) (node (lf 135802505322663) (lf 1144046257687216240) (lf 135802505322663) (lf 135802505322663)) (node (lf 778333) (lf 9372026949020989390894) (lf 778333) (lf 778333)) (node (lf 139104933028021) (lf 101166211096614) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 963870386419851410) (lf 98966985670696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228309023) (lf 7527172388865490616350) (lf 4228309023) (lf 4228309023)) (node (lf 548899) (lf 8855401025763917086774) (lf 548899) (lf 548899)) (node (lf 1153058410315186360) (lf 828743704423596040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88859811120682653817520134) (lf 107214463991860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503909063) (lf 131948912214056) (lf 15503909063) (lf 15503909063)) (node (lf 62129453998121) (lf 8855401035659521736776) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195139) (lf 82472901722126) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3260741) (lf 7231871364596804927524) (lf 9597689991)) (node (lf 29140480991253) (lf 1144026468625399884) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755400) (lf 810743596075876398) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 698139315498287116) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171597) (lf 3473789) (lf 107764488208452) (lf 1171597)) (node (lf 136352328261814) (lf 6420241643651337650206) (lf 136352328261814) (lf 136352328261814)) (node (lf 2056403) (lf 900818887158333492) (lf 2056403) (lf 2056403)) (node (lf 69826975260727) (lf 2056272) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1279072875734794252) (lf 136350381572136) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 175926223028284) (lf 1116979577060229150) (lf 175926223028284) (lf 175926223028284)) (node (lf 1597603) (lf 7896107289032050409536) (lf 1597603) (lf 1597603)) (node (lf 9445872513900345131228) (lf 130851011411976) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1400875) (lf 100061195821110) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 7527055302971760164908) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 1117004865827668044) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3211535) (lf 82473304375316) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 882806691967041556) (lf 1204357)) (node (lf 95119232770189) (lf 1008911876090257472) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175328511995280900106) (lf 8855256905078282829868) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68727060930605) (lf 1135024762163740756) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033271307) (lf 3359067) (lf 11140726822) (lf 5033271307)) (node (lf 134702322458773) (lf 1008923970718318659) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 900815588623450158) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507124990184) (lf 675621316220600340) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5704425477) (lf 864780749256523806) (lf 140753863868496) (lf 5704425477)) (node (lf 2056371) (lf 9297942726354516951070) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 9371954894725486215220) (lf 1826911) (lf 1826911)) (node (lf 140204310192311) (lf 1130512371275055172) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 417827) (lf 1116987276527599660) (lf 417827) (lf 417827)) (node (lf 1663171) (lf 1008901980485435432) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8855401031261475225664) (lf 16443547813) (lf 16443547813)) (node (lf 141304359002361) (lf 6051207673089068548108) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 90170020102166) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 109964249694280) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 9298059827641410191404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057627309) (lf 9150666042126304673878) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13758472325) (lf 3178857) (lf 15973417070) (lf 13758472325)) (node (lf 11437512784544503480342) (lf 1117015863829921888) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 991319) (lf 1144009971320127534) (lf 991319) (lf 991319)) (node (lf 68727329415221) (lf 747687708499165220) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47830836371463) (lf 1116982328389730334) (lf 47830836371463) (lf 47830836371463)) (node (lf 12953559213) (lf 9150404802561591132190) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 8265060179407863906358) (lf 1843297) (lf 1843297)) (node (lf 136905775554745) (lf 17181925456) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810742502000967812) (lf 1008901980485607470) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026930679425286276) (lf 1117002666804314152) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257863) (lf 8265060189303468556360) (lf 15638257863) (lf 15638257863)) (node (lf 141303956250849) (lf 882806691430170636) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 1107986673470193686) (lf 13221798021)) (node (lf 3691421747) (lf 963882476215304259) (lf 3691421747) (lf 3691421747)) (node (lf 14966907023) (lf 9371909854331165917228) (lf 14966907023) (lf 14966907023)) (node (lf 69826438291503) (lf 698136016694919176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1171591) (lf 3252619) (lf 16375513168) (lf 1171591)) (node (lf 9076653869361651925158) (lf 1135043458626453624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007711) (lf 7896026217641687826484) (lf 1007711) (lf 1007711)) (node (lf 9298276040563618513076) (lf 1130533259983028262) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1543675913) (lf 109955995164712) (lf 1543675913) (lf 1543675913)) (node (lf 8523341855) (lf 8855337962174994251806) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 8855446061760190873654) (lf 1990885) (lf 1990885)) (node (lf 1040507) (lf 82472499068936) (lf 1040507) (lf 1040507))) (node (node (lf 127005338427527) (lf 1008905283517022260) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 1008923970718318632) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 9150593976835685220424) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3318163) (lf 8560027918612425900046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 108862657576996) (lf 10134610055)) (node (lf 11363464594523139899412) (lf 123156241842260) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16309215443) (lf 7527091332868290822190) (lf 16309215443) (lf 16309215443)) (node (lf 17114718383) (lf 747682759690207244) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 3383707) (lf 129754720993360) (lf 1204243)) (node (lf 499755) (lf 7527046288075924013086) (lf 499755) (lf 499755)) (node (lf 9224371956932425629850) (lf 918833285667848244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113039213253971786519593014) (lf 16846258284) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1288081174635470870) (lf 810742501865848876) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 21475369022) (lf 8855401012569777553438) (lf 21475369022) (lf 21475369022)) (node (lf 7852597349) (lf 9298059838636526469184) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 1062950676256882696) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745468587) (lf 1008906383028650038) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 9150368781461153497132) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8855401037858544992332) (lf 1925227) (lf 1925227)) (node (lf 3424537) (lf 828752501322055700) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1071957876316946452) (lf 1204359)) (node (lf 130303739076749) (lf 1116998271643877440) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 7527136367765052981292) (lf 1925323) (lf 1925323)) (node (lf 110016382146554406048989228) (lf 1135030259721961556) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 3318163) (lf 135251071254566) (lf 11476787339)) (node (lf 9002839869819446395028) (lf 1117010366271782998) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951430) (lf 9371846805035894243374) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1990771) (lf 101165472841748) (lf 1990771) (lf 1990771))) (node (node (lf 98966046916740) (lf 918821190502998046) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150015983770) (lf 810734799982854174) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 864791189650931766) (lf 8523604055) (lf 8523604055)) (node (lf 9372063017957968232630) (lf 1130531062973005892) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1466531) (lf 1144008874291871788) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 100061195714600) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449944167) (lf 8855446067257749012544) (lf 7449944167) (lf 7449944167)) (node (lf 141304358969585) (lf 828752500785184780) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 91269531746326) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 1080973869248479299) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 9150503889449974857772) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 9372062999808240975958) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 3244397) (lf 108864805060676) (lf 1171471)) (node (lf 105015777091751) (lf 1135030259721961539) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120868937) (lf 9298122879135705120814) (lf 8120868937) (lf 8120868937)) (node (lf 68727329300533) (lf 138001058660388) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 118208171532435) (lf 1134993975838007326) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 7527136360068471586846) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 9371864823832450269238) (lf 17248821469) (lf 17248821469)) (node (lf 141303956283625) (lf 1130538761970434152) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412526040113556504708) (lf 1135002771931029550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027664485213765386246) (lf 963882476215304232) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040911015) (lf 9371864833728054919240) (lf 16040911015) (lf 16040911015)) (node (lf 9482770506747171700960) (lf 1153029266142167052) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 8560172038198548529174) (lf 2617319431)) (node (lf 12282405043) (lf 1008918479804039244) (lf 12282405043) (lf 12282405043)) (node (lf 130855441318030) (lf 9371954890327439704108) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735783) (lf 16845438984) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96217938911371) (lf 3408249) (lf 130857453863016) (lf 96217938911371)) (node (lf 9076653868811560468630) (lf 1144052854756982908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 864790090139303988) (lf 1810635) (lf 1810635)) (node (lf 1135043461982748852) (lf 1507483) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 153933104447496) (lf 10939433000) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114341567) (lf 918821191039942686) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 9150666024534118629430) (lf 1990887) (lf 1990887)) (node (lf 2056427) (lf 90169080578056) (lf 2056427) (lf 2056427))) (node (node (lf 1035927981061849222) (lf 1135006073083625524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 1117015860944044072) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 9298239987019668127816) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 17181032462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 130852890460196) (lf 13355901063)) (node (lf 101716973740197) (lf 131948912214083) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158293) (lf 8855256906177794457646) (lf 64327135158293) (lf 64327135158293)) (node (lf 62129856946257) (lf 101165472776204) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 3506559) (lf 140753864425588) (lf 12013707411)) (node (lf 11585104751533025017898) (lf 8855211861385427648542) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8389402717) (lf 1008905279020630068) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538359) (lf 16846323828) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 14966579351) (lf 864785697394393132) (lf 14966579351) (lf 14966579351)) (node (lf 17248559295) (lf 8855446048566051340318) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 8265060184905422045248) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902398014) (lf 1153029265873731592) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15772016811) (lf 1080971125167358006) (lf 15772016811) (lf 15772016811)) (node (lf 7047028745) (lf 7084360466799689891884) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 8855446073854818779212) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 9002749779680795328532) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 107762072190996) (lf 90119)) (node (lf 59926403915789) (lf 1144021519950659638) (lf 59926403915789) (lf 59926403915789)) (node (lf 127556839325892) (lf 9297969755648862617644) (lf 127556839325892) (lf 127556839325892)) (node (lf 9224444023324234301610) (lf 9372026965513663807564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205152082650513412) (lf 3539277) (lf 7305793448880598712356) (lf 9740205152082650513412)) (node (lf 103916265447589) (lf 138549404860500) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726246480931749908) (lf 864786791604420654) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657386792662138960) (lf 1130531059214909452) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1220629) (lf 774706001822973982) (lf 1107993268392165444) (lf 1220629)) (node (lf 2056381) (lf 7379481342685233922078) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 8265105214304626065460) (lf 8389369933) (lf 8389369933)) (node (lf 136905775440055) (lf 16845832272) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 15101075615) (lf 94568939421740) (lf 15101075615) (lf 15101075615)) (node (lf 1153027620231151800) (lf 9298239963929923944478) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 963875879145603136) (lf 16443580645) (lf 16443580645)) (node (lf 141304358887647) (lf 6051171644292049518604) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335443) (lf 3457325) (lf 8560172037099036901396) (lf 1335443)) (node (lf 8707709974640019669132) (lf 1144019869408149568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 9150449846254446313516) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1135043453861691476) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3020005381) (lf 3539297) (lf 1107976775717748774) (lf 3020005381)) (node (lf 65424633258023) (lf 1144031964036055126) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 9298077843139431333934) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443662515) (lf 1130533258775068692) (lf 16443662515) (lf 16443662515))) (node (node (lf 12080816260) (lf 107212987596830) (lf 12080816260) (lf 12080816260)) (node (lf 4094074925) (lf 9371756724247253647390) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 7527172402059630149686) (lf 17114603743) (lf 17114603743)) (node (lf 66528440393833) (lf 1107994370387132486) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274378863047984037892) (lf 878307492130979886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 963875879145439272) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927751) (lf 9298239982621621616704) (lf 7449927751) (lf 7449927751)) (node (lf 141304358772929) (lf 9076536751577721241612) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11074084997) (lf 3473719) (lf 129752439291926) (lf 11074084997)) (node (lf 131403384938639) (lf 1144024264971190339) (lf 131403384938639) (lf 131403384938639)) (node (lf 990904631520952460) (lf 1116987273641623596) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 9298276029010826690656) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1215997190170861578) (lf 3482023) (lf 17181474884) (lf 1215997190170861578)) (node (lf 135802102669463) (lf 1117024659922944112) (lf 135802102669463) (lf 135802102669463)) (node (lf 991329) (lf 9371954891426951331886) (lf 991329) (lf 991329)) (node (lf 136905641320629) (lf 11141341222) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118209782145159) (lf 94568939094056) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592287) (lf 9150449838557864919070) (lf 4362592287) (lf 4362592287)) (node (lf 843843) (lf 1135007169977679926) (lf 843843) (lf 843843)) (node (lf 9445854497302812360888) (lf 140754334695542) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 56628540203047) (lf 864790095440904244) (lf 56628540203047) (lf 56628540203047)) (node (lf 13490512007) (lf 1144026463994478632) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 1135017065582329928) (lf 1908841) (lf 1908841)) (node (lf 9482761497348356702400) (lf 1153049057351761932) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 1153049058022850582) (lf 2617434119)) (node (lf 16308920467) (lf 1135019264605519939) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 9372062976718496792620) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 137997836746760) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3391869) (lf 17181818990) (lf 11745222791)) (node (lf 105565532897460) (lf 1008893184392364062) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056415) (lf 9298023803242437673012) (lf 2056415) (lf 2056415)) (node (lf 69827109511223) (lf 16845946950) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 156136825323532) (lf 123151745310760) (lf 156136825323532) (lf 156136825323532)) (node (lf 17114325167) (lf 963857187447930910) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 9372080996614564446262) (lf 1925283) (lf 1925283)) (node (lf 114852565098911132447113276) (lf 108860778528776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727112224777) (lf 900827140072210486) (lf 57727112224777) (lf 57727112224777)) (node (lf 4899528713) (lf 1144052852273938472) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803273) (lf 963882476215369804) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178765) (lf 1044913185855504398) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 130851816718356) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 105558753960000) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 127556839325832) (lf 819749695819005996) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478765) (lf 1008923970718318676) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1138699) (lf 3539285) (lf 9076843009546522525732) (lf 1138699)) (node (lf 134702591025317) (lf 139648916504660) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667543) (lf 9150449847353957941294) (lf 7986667543) (lf 7986667543)) (node (lf 141303419347177) (lf 10403037198) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 172037) (lf 810734798842003486) (lf 1044943972181082182) (lf 172037)) (node (lf 2056383) (lf 8264925058224903012382) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 8855446060660679245876) (lf 16980386013) (lf 16980386013)) (node (lf 135805995245751) (lf 135252279517302) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 303139) (lf 1008900885470511148) (lf 303139) (lf 303139)) (node (lf 680003) (lf 9372080983420424912926) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1135012667535818816) (lf 15906676933) (lf 15906676933)) (node (lf 9445881521099733975230) (lf 828743704692031500) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3457327) (lf 140747421122580) (lf 872488965)) (node (lf 61026049810471) (lf 918844288233209928) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 8265042159511796252716) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 9150593984532266614870) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988683) (lf 3260771) (lf 1507408) (lf 11610988683)) (node (lf 11437512784544503578662) (lf 1080987063388209219) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967255) (lf 1080959575597416494) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056519836713138) (lf 16845553686) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691241495) (lf 1008913529518686238) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 7896026205547059920926) (lf 8389107757) (lf 8389107757)) (node (lf 2089183) (lf 8855337975369133785142) (lf 2089183) (lf 2089183)) (node (lf 1693419988264583272) (lf 138004547862608) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 125906229502117) (lf 963865983540813870) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649893058) (lf 918844280247222312) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6912794663) (lf 9372081002112122585152) (lf 6912794663) (lf 6912794663)) (node (lf 141304224686305) (lf 127552744914956) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13221601413) (lf 3440955) (lf 891813891356016662) (lf 13221601413)) (node (lf 1071961176664260750) (lf 112155823800387) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097415308) (lf 8855401020266358947884) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856897071) (lf 9372063014101892137072) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1171595) (lf 3277173) (lf 15570108496) (lf 1171595)) (node (lf 135802505322647) (lf 1144046259834699888) (lf 135802505322647) (lf 135802505322647)) (node (lf 761931) (lf 9298276001523035996206) (lf 761931) (lf 761931)) (node (lf 136905641205941) (lf 891803996086911014) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 963870385950048390) (lf 100066497314856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341879) (lf 900806792530427934) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 9150548930943806783542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058410180968632) (lf 7231790284410349322248) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 88859811120685952352403462) (lf 963869287243235380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430036103) (lf 136347495596072) (lf 14430036103) (lf 14430036103)) (node (lf 66527500509225) (lf 9150548940839411433544) (lf 66527500509225) (lf 66527500509225)) (node (lf 3219847) (lf 90169483231246) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 8560036937906308562980) (lf 10134560903)) (node (lf 64324987412517) (lf 117658683621460) (lf 64324987412517) (lf 64324987412517)) (node (lf 1513262256791060552) (lf 7896017207143898185774) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718439) (lf 1130484879725854732) (lf 17114718439) (lf 17114718439))) (node (node (lf 1171593) (lf 3506557) (lf 1044942878038360132) (lf 1171593)) (node (lf 136352328261812) (lf 6641602572536254922782) (lf 136352328261812) (lf 136352328261812)) (node (lf 1728667) (lf 8265042163909842763828) (lf 1728667) (lf 1728667)) (node (lf 69826975162455) (lf 15570526312) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1302559) (lf 138549404860456) (lf 1302559) (lf 1302559)) (node (lf 175926223028284) (lf 1134993975838146590) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 8265042170506912530496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131196) (lf 17180983304) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154485291) (lf 963870386754863158) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 7895990184446622285868) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 1135019264605585484) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244303) (lf 828744804740546580) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 101165002522644) (lf 1335429)) (node (lf 130303739125925) (lf 1008913531800387648) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679563) (lf 9297978762848117375020) (lf 1679563) (lf 1679563)) (node (lf 62129722466349) (lf 1144031961552699476) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885804043) (lf 3391835) (lf 127554489745446) (lf 2885804043)) (node (lf 6936804533563976614036) (lf 1008923977362178134) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 8265042160611307880494) (lf 135804116164759) (lf 135804116164759)) (node (lf 140753663541484) (lf 1130494775867523092) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5704687637) (lf 864777994370547742) (lf 5704687637) (lf 5704687637)) (node (lf 1400987) (lf 9371729702649489375262) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 9298239976024551850036) (lf 6510338135) (lf 6510338135)) (node (lf 135805189939383) (lf 107762542051396) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 1116999921515298860) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 1008905279020367912) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9150548936441364922432) (lf 15369543845) (lf 15369543845)) (node (lf 141304359002353) (lf 675616915288408076) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 7231862349700968775702) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 963880284506996808) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939107644646129676) (lf 9371846803936382615596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 9298239994716249522262) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758734477) (lf 3211625) (lf 16376070260) (lf 13758734477)) (node (lf 101717107957927) (lf 1117015860944044099) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510256201) (lf 8265105211006091182126) (lf 6510256201) (lf 6510256201)) (node (lf 68727597867093) (lf 11007123492) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 1116979577060089886) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980123837) (lf 9297978755151535980574) (lf 16980123837) (lf 16980123837)) (node (lf 6510338129) (lf 8855355989767643299894) (lf 6510338129) (lf 6510338129)) (node (lf 141303956300009) (lf 1130533264412213352) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1026919682631049378) (lf 1008913530592428078) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026932878448541828) (lf 1135017065582231592) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 8855355999663247949896) (lf 15638257831) (lf 15638257831)) (node (lf 141303956250817) (lf 101164465651724) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 140749837615126) (lf 7231862348606289805445)) (node (lf 3691405331) (lf 963882483530252364) (lf 3691405331) (lf 3691405331)) (node (lf 16040648847) (lf 8855446056262632734764) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735787) (lf 738675560167014408) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11745353871) (lf 3277175) (lf 16509747280) (lf 11745353871)) (node (lf 9076653869361651925142) (lf 1144050655733727352) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765696389844770111562) (lf 8264961099116549947444) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1135043461982863540) (lf 1071947981182058534) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 188437) (lf 112155286634531) (lf 188437) (lf 188437)) (node (lf 12953575607) (lf 9150485867354883948574) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 9150593966940080570422) (lf 1876163) (lf 1876163)) (node (lf 2072827) (lf 828744803935240200) (lf 2072827) (lf 2072827))) (node (node (lf 819750800901554310) (lf 1008905279020490804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453701) (lf 1080981565829988392) (lf 44535120453701) (lf 44535120453701)) (node (lf 108807751488355205487591464) (lf 9298167929425630068808) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326211) (lf 747675608838094862) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11006509092) (lf 11208351879)) (node (lf 11363716799950764785700) (lf 123151745450051) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 14430134419) (lf 819750795330633774) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762366017710) (lf 1130494775330652172) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1543675923) (lf 3408255) (lf 17181376592) (lf 1543675923)) (node (lf 516147) (lf 774706002963824670) (lf 516147) (lf 516147)) (node (lf 1810525) (lf 8265060178308352278580) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 15973179502) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1288081174635470862) (lf 819749693805658147) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 21475369020) (lf 9150548917749667250206) (lf 21475369020) (lf 21475369020)) (node (lf 7047258181) (lf 9371846814931498893376) (lf 7047258181) (lf 7047258181)) (node (lf 2089087) (lf 140749837500424) (lf 2089087) (lf 2089087))) (node (node (lf 11611234443) (lf 1008906378532118582) (lf 11611234443) (lf 11611234443)) (node (lf 7047094345) (lf 9297942734051098345516) (lf 7047094345) (lf 7047094345)) (node (lf 7449976939) (lf 9150548943038434689100) (lf 7449976939) (lf 7449976939)) (node (lf 3375389) (lf 7231862348601457147924) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 1098979474081218580) (lf 1335431)) (node (lf 846771849111306380) (lf 1116998268757762112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663115) (lf 864785692092792876) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 1144037459110920276) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 17181229094) (lf 7453250302387237781643)) (node (lf 9002857884217955877012) (lf 1117010368419266646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 918829987132964910) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986913395) (lf 101165002874900) (lf 7986913395) (lf 7986913395))) (node (node (lf 10000416900) (lf 918841536971112478) (lf 10000416900) (lf 10000416900)) (node (lf 4362575925) (lf 7896017198347805163550) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 7896071254737473241142) (lf 6376054815) (lf 6376054815)) (node (lf 9150697582724241866934) (lf 1130533261996294212) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1008906378532012072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986815079) (lf 9150593972437638709312) (lf 7986815079) (lf 7986815079)) (node (lf 141304358969569) (lf 7231862344203410636812) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 828753600967917590) (lf 4630683653)) (node (lf 96218744414351) (lf 1117002666804314179) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 9371864818334892130348) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167116) (lf 9372081014206750490710) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 25840603750411) (lf 3285391) (lf 13153992772) (lf 25840603750411)) (node (lf 105015777091735) (lf 1135030264486920288) (lf 105015777091735) (lf 105015777091735)) (node (lf 696393) (lf 9371909855430677545006) (lf 696393) (lf 696393)) (node (lf 68727329169461) (lf 1130512369127571492) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782145171) (lf 1135014319085289502) (lf 118209782145171) (lf 118209782145171)) (node (lf 1135012671898681516) (lf 864777995511398430) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 140752589668572) (lf 963870381587464246) (lf 140752589668572) (lf 140752589668572)) (node (lf 141303956283577) (lf 1130537662727225452) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1368103) (lf 1135014320159031342) (lf 1368103) (lf 1368103)) (node (lf 12027736542807803314182) (lf 1008918473160097832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577781959) (lf 963880277192114248) (lf 16577781959) (lf 16577781959)) (node (lf 9482770506747171700928) (lf 891789697402585100) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 891795194960723990) (lf 4764803079)) (node (lf 12148170899) (lf 1080976073842098252) (lf 12148170899) (lf 12148170899)) (node (lf 130856783528078) (lf 9150666019036560490540) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194343) (lf 882790748243132424) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671480971) (lf 3449251) (lf 134155988795496) (lf 10671480971)) (node (lf 106115288719541) (lf 1144052852273938499) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 7896071253637961613364) (lf 2056413) (lf 2056413)) (node (lf 2023543) (lf 2056376) (lf 2023543) (lf 2023543))) (node (node (lf 1302683) (lf 13086916648) (lf 1302683) (lf 1302683)) (node (lf 12819292335) (lf 8265060166213724373022) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 9298239977124063477814) (lf 1892547) (lf 1892547)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701))) (node (node (lf 8486322024707295297670) (lf 1144013272338382900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 1135030259721961512) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915977) (lf 9372026963314640552008) (lf 136904835915977) (lf 136904835915977)) (node (lf 3383707) (lf 882806691564388366) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 134151425392676) (lf 13356032135)) (node (lf 101716973740181) (lf 131954482479188) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852433477) (lf 9150404811357684154414) (lf 7852433477) (lf 7852433477)) (node (lf 62129856913489) (lf 138001058463756) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161191059) (lf 3539327) (lf 891820483728162884) (lf 14161191059)) (node (lf 1564861) (lf 9150359766565317345310) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 1080962874132299828) (lf 794717) (lf 794717)) (node (lf 140204444672231) (lf 16510050422) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12819095695) (lf 900827139401121836) (lf 12819095695) (lf 12819095695)) (node (lf 12953559225) (lf 9150593953745941037086) (lf 12953559225) (lf 12953559225)) (node (lf 7852564549) (lf 8855355995265201438784) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544365527102) (lf 891787498379329544) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8633859947400709554314) (lf 1116992774085738550) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 7527082324569524437036) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 9150593979034708475980) (lf 15906726091) (lf 15906726091)) (node (lf 3490077) (lf 9076536755975767752724) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548871) (lf 3473695) (lf 9932767252) (lf 548871)) (node (lf 11068316684945203691532) (lf 900825483422752832) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514207752328) (lf 9371756731943835041836) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941613) (lf 9298276018015710412876) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 3178833) (lf 9076680879959936892964) (lf 13490004103)) (node (lf 103916265447573) (lf 138546787287107) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 7896071250339426730030) (lf 1761367) (lf 1761367)) (node (lf 132507192107241) (lf 1130533258238197772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 172051) (lf 783715955963707422) (lf 140750642348100) (lf 172051)) (node (lf 1564851) (lf 7527055295275178770462) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 9150548929844295155764) (lf 761933) (lf 761933)) (node (lf 136905775308983) (lf 138004548485228) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1843393) (lf 94563637682220) (lf 1843393) (lf 1843393)) (node (lf 565315) (lf 9372026940224896368670) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1008911876090396736) (lf 15638241477) (lf 15638241477)) (node (lf 140204310388927) (lf 639588118269378572) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3506477) (lf 8707745989688981749780) (lf 1597587)) (node (lf 1062952877763625100) (lf 1144019866924638272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535388872717) (lf 9371810775139363586092) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1144050653250650196) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5167489029) (lf 3162467) (lf 1153049059096592422) (lf 5167489029)) (node (lf 65424633258007) (lf 1144031961552699459) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510272597) (lf 9371864819434403758126) (lf 6510272597) (lf 6510272597)) (node (lf 16577880275) (lf 1130537656821645332) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 963859941058854942) (lf 1237015) (lf 1237015)) (node (lf 499765) (lf 7084369466302363254814) (lf 499765) (lf 499765)) (node (lf 1827031) (lf 900819986669961270) (lf 1827031) (lf 1827031)) (node (lf 8121147509) (lf 140750777180230) (lf 8121147509) (lf 8121147509))) (node (node (lf 88255274414891845003001860) (lf 918829986596020270) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713432342661) (lf 1008911876090232872) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449927719) (lf 9372026958916594040896) (lf 7449927719) (lf 7449927719)) (node (lf 141304224751857) (lf 91268860657676) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 130851950936086) (lf 13221568645)) (node (lf 855780147877691534) (lf 1144024269602144328) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062962225558880396) (lf 1135001672419541036) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007367613317292) (lf 9372063005305799114848) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1215997190170861574) (lf 3178869) (lf 13288210502) (lf 1215997190170861574)) (node (lf 100617327796375) (lf 1117024662070427760) (lf 100617327796375) (lf 100617327796375)) (node (lf 991305) (lf 9150666020136072118318) (lf 991305) (lf 991305)) (node (lf 139104664576181) (lf 11141079078) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 819742003734659206) (lf 95668450738216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523358271) (lf 9298023791147809767454) (lf 8523358271) (lf 8523358271)) (node (lf 876611) (lf 1144014369366638646) (lf 876611) (lf 876611)) (node (lf 1153058410315284664) (lf 630578719991365640) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 56628003266567) (lf 98966985932852) (lf 56628003266567) (lf 56628003266567)) (node (lf 127008023060679) (lf 117653516222504) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642313) (lf 1144024264971288648) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162371) (lf 828743704826249230) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 1153051257046138902) (lf 4764917767)) (node (lf 8929043885775664726162) (lf 1144026466477916236) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192781) (lf 9372080991117006307372) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718443) (lf 1044920334828765192) (lf 17114718443) (lf 17114718443))) (node (node (lf 11745353871) (lf 3416479) (lf 17181868148) (lf 11745353871)) (node (lf 1116998273120780468) (lf 1080950779504033822) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1826971) (lf 9371810779537410097204) (lf 1826971) (lf 1826971)) (node (lf 66528440148023) (lf 1269840) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 156136825651220) (lf 123158389325864) (lf 156136825651220) (lf 156136825651220)) (node (lf 17114325151) (lf 1008893184392724510) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 7527172407557188288576) (lf 1990851) (lf 1990851)) (node (lf 141304224719085) (lf 9127460872) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1333122667058085924) (lf 918834390481076278) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 57729259986953) (lf 6715398563727063498796) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063176) (lf 1008918473160163404) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244301) (lf 1098956382189256718) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 134150351650836) (lf 1106053)) (node (lf 90673421238057828838834188) (lf 107215269298240) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127556839309448) (lf 7896026213243641315372) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930661) (lf 1080981565829988436) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1006739467) (lf 3211609) (lf 12349390886) (lf 1006739467)) (node (lf 134702591025301) (lf 139646433132611) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426781003847) (lf 9371810776238875213870) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153054011731837160) (lf 16845488142) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 434197) (lf 819744752982736926) (lf 1108013059601662032) (lf 434197)) (node (lf 1466539) (lf 8855220868584682405918) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 9150593965840568942644) (lf 16980353229) (lf 16980353229)) (node (lf 140204310323415) (lf 17181376667) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 319523) (lf 1008900880973979692) (lf 319523) (lf 319523)) (node (lf 1614019) (lf 1008900880973791272) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 1144019866924777536) (lf 15906676901) (lf 15906676901)) (node (lf 9445881521099197104318) (lf 7231790286609372577804) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 1153049057888632852) (lf 1409359877)) (node (lf 61026049810447) (lf 109956800512035) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 8855337969871575646252) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 9298167937122211463254) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472331) (lf 3309923) (lf 15570763880) (lf 13758472331)) (node (lf 11437512784544503578646) (lf 1080987068958376032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794711) (lf 1116988373153251374) (lf 794711) (lf 794711)) (node (lf 2007157) (lf 101165472858134) (lf 2007157) (lf 2007157))) (node (node (lf 5838725143) (lf 1080953531370700830) (lf 5838725143) (lf 5838725143)) (node (lf 1024061) (lf 8264961087021922041886) (lf 1024061) (lf 1024061)) (node (lf 1826975) (lf 9298059833138968330294) (lf 1826975) (lf 1826975)) (node (lf 141303956300021) (lf 138004682096720) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125905692565637) (lf 963877534318641198) (lf 125905692565637) (lf 125905692565637)) (node (lf 918844288368394372) (lf 109956800512040) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040927463) (lf 918844280784126024) (lf 16040927463) (lf 16040927463)) (node (lf 141304224686273) (lf 135249326424076) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074183301) (lf 3473723) (lf 101165136740374) (lf 11074183301)) (node (lf 1071961176664227982) (lf 112163272949836) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040681671) (lf 9150548925446248644652) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 9372081028500401651824) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10671480967) (lf 3309941) (lf 15838576720) (lf 10671480967)) (node (lf 135801968320663) (lf 1135043456478969976) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007709) (lf 9372062977818008420398) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 1044926383417786406) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386419851398) (lf 105564055535656) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228243487) (lf 7896107270340352737310) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 9298122883533751631926) (lf 1892581) (lf 1892581)) (node (lf 2056315) (lf 666607517010395144) (lf 2056315) (lf 2056315))) (node (node (lf 100617059360903) (lf 963877534721294388) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 138546787287080) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487820872) (lf 9298122893429356281928) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227907) (lf 7231862345302922264590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 12349374500) (lf 11208302727)) (node (lf 64324987412501) (lf 117653516222531) (lf 64324987412501) (lf 64324987412501)) (node (lf 1513271052884082760) (lf 8264952088618760306734) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140203773452463) (lf 738675560435449868) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155209) (lf 3539325) (lf 1062957276547874884) (lf 1155209)) (node (lf 516157) (lf 7084324430306089467934) (lf 516157) (lf 516157)) (node (lf 2056395) (lf 9298059832039456702516) (lf 2056395) (lf 2056395)) (node (lf 69826975162423) (lf 16846225512) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1288063580368977934) (lf 139648916504616) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028284) (lf 1144001175227105310) (lf 175926223028284) (lf 175926223028284)) (node (lf 1876069) (lf 8855337980866691924032) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 882806691161735176) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7181033515) (lf 963877534855512118) (lf 7181033515) (lf 7181033515)) (node (lf 7047028805) (lf 8264925065921484406828) (lf 7047028805) (lf 7047028805)) (node (lf 1117024664621465800) (lf 1144026463994544204) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277079) (lf 675621313334919188) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1044936278552674324) (lf 1597573)) (node (lf 130303739125901) (lf 1080969474624847936) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772262603) (lf 9371765739143089799212) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429645) (lf 1080987063388209236) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9597722763) (lf 3490139) (lf 129753513033766) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 1080981569252753494) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 8855337970971087274030) (lf 122609976533143) (lf 122609976533143)) (node (lf 140753663541480) (lf 10403086356) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3556941829) (lf 900806791725080606) (lf 3556941829) (lf 3556941829)) (node (lf 2056363) (lf 6715425577628246376478) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 9372080995515052818484) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363734) (lf 138001863278660) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1368227) (lf 1135001675037114412) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 864791188308672552) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 9298122889031309770816) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002337) (lf 6125057699778824273932) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 7305649325995941199894) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 1008916274136809507) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939109294114897932) (lf 918828887621337132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127590573) (lf 9372026971011221946454) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112711552835717) (lf 3309929) (lf 16510287990) (lf 112711552835717)) (node (lf 101717107957911) (lf 1117015865977405536) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120967253) (lf 8855401021365870575662) (lf 8120967253) (lf 8120967253)) (node (lf 68727597867061) (lf 16845668388) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 84023517546408279781031942) (lf 1116999920575774750) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 9371765731446508404766) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348688) (lf 9150503894947532996662) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956299961) (lf 1130534363923857512) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1026915284114751620) (lf 1116988376039227438) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 1144024264971190312) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 9150503904843137646664) (lf 16577847527) (lf 16577847527)) (node (lf 141303956119745) (lf 1062950676525318156) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1105927) (lf 3375425) (lf 7305793441184017317910) (lf 1105927)) (node (lf 7717969971) (lf 1008918477656555596) (lf 7717969971) (lf 7717969971)) (node (lf 130856783528134) (lf 9150593961442522431532) (lf 130856783528134) (lf 130856783528134)) (node (lf 16175194347) (lf 747682759421771784) (lf 16175194347) (lf 16175194347))) (node (node (lf 1302671) (lf 3309943) (lf 2097232) (lf 1302671)) (node (lf 9076626847213796245654) (lf 1144050653250650179) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 9150404814656219037748) (lf 1827037) (lf 1827037)) (node (lf 1117027414004498612) (lf 1130534359494672422) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 188425) (lf 112161125400616) (lf 188425) (lf 188425)) (node (lf 12953575599) (lf 9298059819944828796958) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 9298167919530025418806) (lf 1876131) (lf 1876131)) (node (lf 2089211) (lf 7231799291609604079624) (lf 2089211) (lf 2089211))) (node (node (lf 1035927981531652258) (lf 1008913530995081268) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 4899528773) (lf 1144031961552699432) (lf 4899528773) (lf 4899528773)) (node (lf 108807751488355205353373736) (lf 9371954905720602493000) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3482023) (lf 12349194254) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 127554355527716) (lf 13355835527)) (node (lf 11363716799950764785684) (lf 123158389325908) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16309182611) (lf 7896026214343152943150) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 10403020812) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3441023) (lf 140753059119208) (lf 3422724115)) (node (lf 516139) (lf 7895981169550786134046) (lf 516139) (lf 516139)) (node (lf 6510321749) (lf 9150503893848021368884) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672243) (lf 16846274670) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10671546511) (lf 819749701120606252) (lf 10671546511) (lf 10671546511)) (node (lf 12953575609) (lf 9298122870339612098590) (lf 12953575609) (lf 12953575609)) (node (lf 7047258149) (lf 918839882737614912) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529118) (lf 882780299124572168) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15772000427) (lf 1008913531129298998) (lf 15772000427) (lf 15772000427)) (node (lf 5436416009) (lf 9371729710346070769708) (lf 5436416009) (lf 5436416009)) (node (lf 7315742795) (lf 9298122895628379537484) (lf 7315742795) (lf 7315742795)) (node (lf 3391773) (lf 7305649324896429572116) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 1107986673335975956) (lf 1597575)) (node (lf 1062952877763674276) (lf 1116999922857476160) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772246155) (lf 7896071249239915102252) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873101) (lf 1117024657037197396) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1155085) (lf 3408225) (lf 1062950678270148646) (lf 1155085)) (node (lf 9002857885867424645268) (lf 1135024764781297750) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951382) (lf 8265060175009817395246) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7852679219) (lf 138001058529300) (lf 7852679219) (lf 7852679219))) (node (node (lf 12080816274) (lf 86867056025630) (lf 12080816274) (lf 12080816274)) (node (lf 4362575917) (lf 8264952079822667284510) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 8265006136212335362102) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957162926262) (lf 108862053679174) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 29140078370853) (lf 819750800632234030) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 1080963973643681832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274567) (lf 9298167925027583557696) (lf 7047274567) (lf 7047274567)) (node (lf 141304358969537) (lf 7305649320498383061004) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 12349259798) (lf 4630814725)) (node (lf 131403384971431) (lf 1117002671837872200) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 963864884029325356) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167084) (lf 9150666047623862812768) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 25840603750407) (lf 3375473) (lf 127556503011396) (lf 25840603750407)) (node (lf 135802505339063) (lf 1144037461594194016) (lf 135802505339063) (lf 135802505339063)) (node (lf 991317) (lf 8855446057362144362542) (lf 991317) (lf 991317)) (node (lf 112434676557187077582389332) (lf 1044925283906158628) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 100615985488007) (lf 1144003926154002462) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564735) (lf 7896071241543333707806) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 1008906378532257846) (lf 843877) (lf 843877)) (node (lf 136905641238713) (lf 1130538762373087342) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724216359) (lf 1144009973803499566) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 1080976068271767592) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1008916274136907848) (lf 16577781927) (lf 16577781927)) (node (lf 9482770506747171569856) (lf 1098955282677628940) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 8560181045397803286550) (lf 1543626759)) (node (lf 16308936883) (lf 1117004865827602467) (lf 16308936883) (lf 16308936883)) (node (lf 130856783495310) (lf 9298239971626505338924) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507192058031) (lf 1130511267736879112) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11745222795) (lf 3187075) (lf 17181769832) (lf 11745222795)) (node (lf 136901614297269) (lf 1144052856904466556) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810587) (lf 8265006135112823734324) (lf 1810587) (lf 1810587)) (node (lf 69827109511283) (lf 13154607172) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1269907) (lf 117658683621416) (lf 1269907) (lf 1269907)) (node (lf 12819292319) (lf 8855355976573503766558) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 9372026953419035902006) (lf 1892515) (lf 1892515)) (node (lf 14020088513050675347516) (lf 828753600028393480) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 22542605918217) (lf 1144013269854871604) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874311) (lf 1144037459110920232) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 9298276015816687157320) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178761) (lf 101164599869454) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 135250937036836) (lf 7305658333200028598407)) (node (lf 99517816152213) (lf 136350381572180) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704818709) (lf 9297978763947629002798) (lf 5704818709) (lf 5704818709)) (node (lf 62129722695761) (lf 882790748511567884) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013723795) (lf 136350381572163) (lf 1153030369411907652) (lf 12013723795)) (node (lf 1548467) (lf 9297933719155262193694) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1116991671688134708) (lf 6241820749) (lf 6241820749)) (node (lf 140204444672215) (lf 16846340214) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8191210140077751713934) (lf 918828892922937388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197728441) (lf 9298167906335885885470) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 9150503900445091135552) (lf 7852564517) (lf 7852564517)) (node (lf 115457101795695841518534718) (lf 8560181037701221892104) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1417261) (lf 1135007172595253302) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 810742496564248620) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726059) (lf 9298167931624653324364) (lf 15906726059) (lf 15906726059)) (node (lf 3522845) (lf 91269397528596) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p39780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x126a92ec30f048d219e43388e100d24972930c40324c149e6162814ca4d70e3c026926a91af21e446b86f4a4ef0b14175527585da0bac1af827d850e09f418d5273882a117230dc5f50c3549c62c385e8a4df15742af8028a4db0e24154922d249e48ee91d8878a4d711041d8525b8b0e496a934c5a507790b2e37b856c85930b24165831aa4cf0ff42f548a991c222a42a648d79136235a932c19703b521b6019847d23a21afc3e9c7d310d9234646f88d0a4c716cc1fe92618b0e17b292fc28f0dad497643991e8a4b70ff42f352598586076a92bc6a10ece1b4292ac7f71005494e0fd831aa4a300cc8e8524f831e16b40e5524d8b6a467a925c5a923ad492643c923b0391491e02491bea48b0e242d48489077d490e34e86f4a48345b4439523f801e006c1478120a47b003c00d811ca477226c409523989c6110a438c87110c948de2b08674a46b471445952338c7e158436851d1870e15f423e83a087770e241dd44a387220ffc8e844a18942138425152318d4216442b6522f88fe0e82896c38f225948861549220a45b16a424883be8fc7226c3f142d980da022a16bc2d7060e0b62915c5850e7e17b2910c18f244148a6022922780e2022a3f6c8d30fd94896009800f028d488e0078148a443168403281caa43f1a84399871c8fdf22f43f7429f8dfe1c040a5429b853e0bfc14d521d8ea6145c1a9877b2437448c0b952198a4e0f0424d516b80fa45aa8bac52d0cc21e22672c36522e92fee90c8ce5065a2fea90cc323063a0c7c602414f89ba135c1b0878c8297053c00d814aa42f1c048ce46f38b3a15cc34e85cf1166237c46886f28db7065402581b28dab105422c46478db6154c36a46438c8e1544321521591d620964628824a427167c2e9521183da08e2907c595037548362fd8674a4170afc15c831aa4130d74168520781f20522902c54f2407154433a512984721d4c89452018b1a4562438c8df10e20ef28ffc0f9024147f62fd86448e3f453418d86a904cd1c6e38d855b0e3d19e686790d10cf243328e5c2fb2396238a0eec5bf03b947ee1ab9176a3f3434c39590cca3ef0e3c28583b490a723f417d886310a547d615791f391ee210e46e8842a3e316dc3c08718a3df0e3c2ca83b4919321cc47088c8a3db06640fa8028a3d71e0433a51d780ba475a8f4c5ad077b0e241de51e7871201a41df48cd917a23328f2c25b0635478e0cb85bb0ad9478640887dea3bf148c22c51dd8b7601bc0ec51db902222ca8ecd1c5110d475e1c483bd010a21c446f87dea3ab3bec3928efea3a707cc12348c18ea223028e8c0470765473e2b687590d4e13ca8e6c5af0bd1472e4798848a3930d0c1b651c786420dba1cfc387073d0ee61c483b8a38b237c43851c389be13c4222475f8ea21d7a351c7590d4547061c3857507d60e7a351c6a309e546fe07c811ca37b14c41b3878ea3771d5c29487130f1946e61a5812d02e546de2f28698a32b0d0c8ca51b5865a18643b144cd8a6e0dc421bc8a11146217a218c431099a10da8d9c5050c2223028d8c35b0f1d46be24081668ee3143c3b851ad88361d6c29686670f1e0c2430241258eaa1dbc3b886a10b1615b208fc11f002604928d5c195008a164c14681b88f9b01441d747cb801a1f343e551a98a6e1df48d3d12111391fce46e87f2a34b0d943c851a38b0e0eb28d0c5890bd5467e0cb82c103b506962bb81a4a33b0d843c5519b8b0a17a28ccc2630635465e12d82d2a32b0c8c1b8519381f205323c8c7570f211f4e3e988cea323165402983b0a31f226c436480d91c220328b3c26905cd03ee07d831a813b058404e4891917a2242400d16710014636285918b882a11128bcd17910014626324824c8fbb20043ee889d0a6d461e8258383207d46163ab81dd0b7616fc3c851838b7e076a8c0c19703b945fe07f8146a2fb03e40a3517b81ce09328bcc8f311391b4e2b086d2a2ef07cc1265169a2d214da8bac7570a5a19cc3c75173832e17040ee51718f3a1e7c3c98d9e8fcf234c3f348bb91a622ea41ec6a10da11f6e3ed883ca2df1d543b8516d91c2219a8b5c5c103b5208e4738822a2d3239444f516791e6238a8b2c86d1136203a8b1c50f08954586199914a911f219c470888ea2bf20e446e87f88f171d5c3c5515d90ce238445a515b8d6e0ca43b051598bf618fa8abc8bf0d05455641c88dd11d1454e0f982488be3153c38c45ef8bde153c2f8515186ea23b2478c09f0c0e452a461c5b70e3122fe47888f3117d1f5e3eb88c2a2770cac89d514fa242238a8a4c327229145360cc819b0635452e0f98222a25f1d4489751498ea2142435b8760a28f21643fbc8e70fed206e899836c8f931f2440d81f0a28b0cdc10e514386460c7c619483791ce20da8a0c393072a13ca89fc27b226d44f6309820ca27714243098762a273096c89bc1f3066e0c6a89ac50902cd44ce472885898e30d0c1a08c70a263094c157512f8a121d82896c5910765204646f8810a2571f641b948618fb62182453c7c9114e1532894c77d11f220b6462882c905323cc41448c18d061d8c46088e591ce2392893c857224b23cc400512391f620264518808a24323cc478511f813e088a88ec2ff05a5446e19b821ea2330dc43ecc8f111e6215a1bac7d90ff90dce1ba82ef06e5445e27e832102cd445628c834502e5) (ReplayFast.packedGroup 6 0xe82844cdcd25d241ca6e6cfcd0baa41b483a92f901de40cc839906f20d20e2402f818f211247a4971887310ee21ec0968129025e225440a81cd017a41dc7cc87cb227600ac838912d20fa1cac6e690810e6e490c83f52f9a0da01c4045804325ef40cc0aa8ff0a5eb14bc1af817ea493492406152f18842109c84283b1808e161c1d850898b4216b484445d5a0ea4bc42ea8047244d4bce34585e6a5e30f74839528d8b621cc494652498fda003289dc0390b3e48bc92083be90e300e4917859f10e140e67c99039206e40d42cf8063007221c491745d7911621a22ead13b00e22384924453f8bae14fc2ea52ef89163e4a976c58d25894ba603888e0a5c314c40bf52df88320272836d07500da0b64009802b008e010483692e1029205b49748fcd1f2f018c9718f97230616d40ec8229018e1fac3f6916d10ea0ef429f85a9210e3e94835c427073d3e5e0318f9720d64b7c04780c125d71fac3f6916d10ea4a26944839ea5d301b483688e120e54b9e2c186870bd54b86036906d11c20b64023913b20e941b67e6806d05b2004c0a6814902da4b8483a804700824924015845b20da0b042dd81d90452420c0319077018e167c3f68875077941b6839806325c63e5c835906d011e48bc972d2bf01814b8e03191e910ea1fb4060808f1f314b8683a82d90026011c020924900da239c92b8149029a0d7c297845d049e10547e6906920f641c47cc8231084e324296fcf97084e41aa954d26d0aea00f445a916d074149b62ba85d0a4af16e41e85249a0ee0fac838523ba3d248c691d924ea23b44741c2522f884e4702916c74d0d421d2a8add15b23d147be01a87caa36b13842748458a367161c1d951af91ca226a8c2c48920fd456e43d8815039144f62dd81d8a2770fa41ee908491bf135c46f48f38a461b52473c5c107a123862d983d091bf136c22c48dd89fa46ba436c3f110d923563a891b291a7169492448c580a647ba379c7250de522f60cb918491630cb489e48af87c64aa2456c38f246122ae034926c91470e2491641a5831a0692450c75123691d963a88764835306340d441a7831a069a1cdc38707350e761c3839c87470e1c1d141cd831e07321dfc389077d07260c781c88ef31d4c3bc477f8ea61dfa3bdc7530ef51dde3a9877691371d4489d48998ea2456a3b0c7510ec11d8e3a887628efb1d4c3be489787de48ba431c72f24ad202e431880a8fff218c3ff484d91462132441c8a311412156451888284b3215412c47d590aa1f523e8c89b0fa121e644d8878910323144404819918a206241cc8dd1071212e473884a903f239c40f487f91ce21fa427c8f3109d20fe479883e903b22f440e4895917a23523e7c8d30f9d222e469888a8827238420947c791be1f1a2a6c8b10a99224e457854c90fb22b42a648519156153226ac89909a9213e44984d4909b225c26a484b912a1352209c87d08250bee42882fa9067213417d4831909e0bea40fc84b05f509664198258903b20c412c41f1903e07c23e7c81d03e100363e7800c8f8f1f1c00647d18fa200323eac7d5001948ce3b3858b24654b762b0863ea4d3018c934524f80d2493a907c195241d47760cb91dca2eb1d5c8ba51e980d247a23b8c7550ee11f361c787cca3631d5c8d851a3871e468a081c15f02051ab63ac86ac83fb06640fe47898eae1e223c6c7570f191e3e3ab878e83b3065c0ec41d7832e075a0ddc195037506e60ca81b8836b06540da41b7832a06da0eac19703a90ebe1c783ae876b0e3c1da46058eb618123b7c7550edd1db63aa876c8ed71d543b543d187220f42133c19b04cd11e61ca8478836706540d9417f82ba05fa3b9c7550ee544be197912e87630e3c1d843ad871e0eb28c1c07923054a7e296929ea53b16f494e524d80f249328ddc361237546f63ab91bca2e701f48b95191871e464296dc30f06120b4a95fc7e910c90326064802885070b1490f41cb8b42063c95f81ca844f0a0c18d422184420c0411352d989b6117296bc59109454b563328692a5a7011c1ff808aa5a3023c061522f807a48ba967c5fb0c794b360238404a4d705e40a351398b1a49aa3fec35d2271090e3fe82fb114621420edc06f032e47742dd823f0486076a965c06f24b1205642a8814a5931e0438d41db83b64b1e15a831aa58b105422452ad8b6e4ab28edd1db0ba14b0e1c182eaa58314a48d252bfa3b6174a8c1c197059e460a95ed2350ba14aee27484a4a57308a406152b7832e0b0c2df81d6a56b105422b5259832e4962917c3870aea48ba959d14706d54a961c492a487430e1c1d052b1850e047a957c18f039549260c7926904624922956c7810e2d077603c8197059e077292bc58b24ad4aae2cf83bca55315cc3959212a2d7065c8b552a781be00a2952c48b077d4a8e147838305d945ae160916aa4b316fc92c52a180a246fa94fc6732349114e22984f2a53b0e4403d849907a146a628b91a888bf1054279445b88b6138c22f529b8afa120c36052998fca030c3f4c8df0fd14a5e021808aa52b05dc0a4484991e6212417d529387a6022a92dc5b324b54a4619b829ca51f148c29e528d8d421c5a945c5830bf61a1c32052898a7e0ef2943c19722d54a060479280a50b150437a5283866608721d9c38f07654a0692280c324ff1fb443a527d8b6217a293dc4e909c6)) (q (ReplayFast.packedGroup 6 0x9da9a9c29d26a30c3c10f534f8612087a9a6c5010d6a1d82219c4d108654d2e35a912ea6930d5c12653478de21dea9a2c34d0dca1dea9a1c25310914d06136820ea67f16d40eb47f18fe2056a42ac85511d94cf62c981b48fe31fdc3f8533b843a07dc31e53398ac218f299bd15f04f14cd602781b2a667049c36e82d4a66302a457d532f8b1206d2996c589265701140db52e988024ba2933c58724cd4c8e2c29322a6530a2c08f5327a6220c6a7cdc0751f354c962d0805b1f424abc1298349047220b441853238b5e1a2c39d85e8a64314943c6513b890644ea7c9c0751f254c7e02581b6a63b16248e65167a2ce069a986c81307a64c32982c04f26094c6e02580f08d4b1a9413353198b2a014c843531783b21ff4932519f80f2467a149c04f0b260a4c0dc5315809a0eba989c59107694c4630181fca61f165402983b2a61b1f8c042530b84623e82984c0f925e13e162cd8f84a60f0144896445388a2114a982c58926070a2c0dc53018b020e7a835c58120d54bfe2d2802d23ad4bf620b8604a5f7096c16a52f98b4e016c118808523c20722979c08f0462030a978c28b02354bbe2e081d8a5c71f1c3f280aaa57b164c0dc52b989ae127a952c33722954a4e05a8446a5030114949527f8b1206da8eec4b91855461624583dd077d42362d792f2a11316d42c49087a4ca07640dc87fd036d40de2ca81b8a06b0c24111400d8fce00327fec595036d3fde02281b29f4b149c9394fa38a4e126a7d0c5a103c60722226c841055d111e22384db08993e768c5841509ae115a7cdc2450b7646027cbc0f90192481a7c9c245227939c61af82d48bab11dc35481028a83019c95240098d8615b2002c16d031100067e680090a821754201840107a641d48468005206a01bc2da81d9045203bc7cb80631f3a4bbc7c98e6f1ce20eec439887522da1fb4061815500023e248e88fa31f361cfc14781db06fa0bb27cec063011e00e40619089206d3e5e0318fa1257a49fc1dd4005a11a41d4004854100de03bc2da81d90452175420183d3249a460c0318f9d1fee481c0b680051f2e1fb401c8875248a3e927fbcf9b00c6023c01c80c31fee1fb423f8875248a3ff27cec0631f3a4a04843508d8a8217542009072a06b17542a0840108b53e8624590348fd31ffc0b44541801217541e987e9076e018c97192cb01de15048468fa10b52023c1de88750fda030c11491dd08b515063f485d525c6002483a806307a6167c1de88750fda03bc96592b90a811fbe09680c08a83018c2cf83bd238a22cc43b889510ea1fb403787ef230a41fc7cc85cf011e150406186f504520a840ea52b9a5a23e648ee808f25713fde04784271fed4bae1aa8384a51300e4213846f1112221c8b691c525114b9622083b4a5c741dc3f485d500c6002403783d30b3e0ef443a87ed25c616ec07781d90452030c0478f9aa5c70edc22d52d18cfa41ea964c25b05294afe2df81d88fd341cc004928700de17040ec85d507fe03bc83b80090baa0f4c3f49074a57b40d47ce805f25a11fa61ae822920e23adc75a8f99011e48bc213886510d21fa44458005018611b4237816d00be14cc33e90330312420483d82c7070208fc18d40c783f615b2062c4e109d21172002c0c7000a03128f7c48d0de93fd627384f108b138ce2ac863c91a714bc0bf437f85120dfc17648ab8c0602640fe47ef8e5241bc965907e801300247e64137898a38ca004d0691fea17541e991ef20660024201907101de47a4439818f00c60e249718f99011e00e409487ca801317541e98ff520ea41dc1db91ef2066101400487290e5641fc83e88d321010026023848b07a647a4031906f238a22cc43b87ef10ea1fb42d683b71f3e22ac83c858d257e4af40b680c7018206fc0048136a57b41bc95e9080a57f41b421083b4a57b0e0c91d51efa3d221cc0c78063071201b407792e31f3205b4047920702923fc407991ee9feb3fd48344e33895e38ca7fad0750baa41cc1e9840107fe03bc03090711f32109c83b922f10d2222c837908107063fd4236816d247714cc0c4508b8b5e160c34385e8a10b160c2f45083884a47022ebc5d708dd41b68f491d908d940e620a84429ff70d8418d4ff5811e4b949174fd38a1a1daa7e8c28f0e7a0bb27e7c8df251d3f263fb91169f3f15c433f85ce91a7373422d48aba0d2017c83988ab11a648ec83f907b0542420439b92c89f0b0ef433e92bc9b9b1a8439792ac90e3142c22145d5a0ea41b42ea8dcd00de239c7cf8fc91fa2022c023804100863f3c7c288711fea3f4a438c06710e13e7e83a906d0baa373403788e72072022c0158047008216d40ec8229206e010c7fa8f9e9fef030c95f839c9feb16d47fa8ff72456122c0aa8dbd08fa3fea7fbc1551fe53e7e02f90851f3e3fdc841808f25e248ac061908b0fd6120c2be916d074540de81b90351f26018c047842725d6030a81ccdcd00de239c2ea906d20ea40e402f808b008e010497c90729feb05547fa52f9a0ee41c44388f98a45f00e4917503980de239c0458047008240e2921c38505fe0b426e6cfcd1b9a41a2844c7ed10ea122c1dd4dcda112018c83a838920da17546e692e9031e16b48f4887310ea21ec4458815206603bc971812d0252116c0e685af017a3e643e5803920e2161c1d885eb084219dc237513b8afa) (q (ReplayFast.packedGroup 6 0x51260768458a88b0edc44b543f81b203c29adc6c30d5949be28f935aa387160c2f546d38da618fa737c031005a39ba77ecefd07e60fe478a4efd9cc60fac72e4bfd8ac2191244bc4f109ce115a0e5c5fb23c5054676d81511dda057c0ae8bfd0292051c15082c1058a3b1477e91c3287e49bc5248729039641ac02d88b51cb245b444b51c389da139c24d83911dfa1ca40af8161288a00a40ca8eb50aee07840e5805b00c239640768e8c97fb3aac5fe85f3238551161fa8ee6a87f0fec1f78e59008e3b7a937c1e103c63ad40228e5897fb3aac5fe80432387055474b4bfd97fa3aaa835c59d0e52174a5fec1571cb1225e02380431dbe225c74b4a498aea15dc76f80531d6925fe0d5821c90db079476d93031d6917ce0af811c874748bc434888b084e0fac23741519cee0e8c278815f09be05842f9815100520e3c76f8ee7088a109c1c78edf0ac6160c780868d0c7a1d9c77c847d149d05462f9886d0746160c27884e712fe39640a88ee3080217ac34380ed08b905460a883dd1dcd05464bf8e591cee065475a80370be60e8c2c1815110ca292476f906b1dcd292620183b282a3065c76280690b5a057c0ae91c50a8249141df8eab1dfa121c0a882c51db525fe73b81951d6a00dc0cb8ec506060c5410e85f310da0e8c0ef805b128a50fc05483d312ae02143ef91c3238a0ff48f48ee290db057c0b0926e8be72ff476f94451cb20fc40158015002e0e8c2c18e771dce470c21394490be61a1c2fd908b0ada18f4391869b0eba1b0c77c857d10d917ce76f83870b060c442768ef512fe17a4780873b0e6a3be43568efd0afa11f48e8869d0ada168c52488650be6229aa24c4f109ce16bc2d98456a88b2ff4a2254478ab21912a22cedf00863a5c73b847f1dce470c21383e9011236baa1fc5830bd625fe3468f00874725fc1d18edf17fb014474b804702b239621d1ce771de225fc1d182051d6a01140278e590897056474b43a389be13c41cb844b1cee3bc4215897f06060c5411183a3009e3b6ca1f8e97051a2ff2a1fce97287e3be21d1c4df09e20e5c2258e771de210ac2bd897f06060c5411183a300aa3b6c08f828f186e11f477c43a39d6a00ac0218e97021e06a4407918f02220e8aa21c3f908aa3c8aa20c10f1d3550fe2418c3697fb043c5fe543d8b6a07624bfc303062a088c27884df1de239dca1e84491d6a08144bf84291dcd50f6181831504463a0e0af81611d0547868f080849d0706dc0ca85550051260e1a2836e92ff057c0b0897f130600a273fce830852109473f4e839d0610ac78a53198b8201f498c543b815205a230fc61f0c5615b2a1cc39507221272a1bc4fb272550d61a082ab28670dbca18c84310b518063ad860109e550be0cc8197048d50b627e9354a85704ec0a08028a853145c3a984fd1095509e0fc824ca84b0e3c1c98442a84718a430e856ca8431b1c367856c85e7156c2a786d6842313a4271849e84170844179820aa83f4484892835327ca05d432480bb08c14aee29392bb08c150761ac83670f85506e8808f8107b64432a0cc0d3079a116aa0bc31f27795056339824aa8270d94127c6ff0a521e32125c24f0612092aa08c0d90cca0932a07c79b0dfe45d2a06c6ff253d502e03b83d0a81318bc22154078f42501633193fea807218426a54018a4a1e749ffc3650f1d09d635b832d0c261d7c47488eb1072209413a53fd8fb21dea9ebc50d27ad4fee32481bd06ae09229fcc5bf03ad4fde23a8102a7eb0f3436a53f3866a45ba9f8c07503a94fbe054820ca7db07b40df8234a7d74a1c22d53e9a53a239c16953e78c9e4f961a9851f0ef94f8e2e490dea7c314a48d853dfa1621d9c85a53dd864a067c13c53db883a02729ecc5090c264f043b15371820a4dc29ebc7b122dd48de2ad9236a7ab14143b153d3839e0ba28c4c0bb23112086424882104114f4629691b0a79f01e40ea53cda102438c9e5c58f03694f26380878c905f202441753c7837e08ca13ac19f04120be413a53c58c9e1de29e1c25304e94f060f688e311d620a441287d7046a08240f08680a77f4a7422d53bd83da0832450c50511414eee35e938ca773199406c845ca76f1ea49dac6cb0edd4ece324877ca7631074066809ca413073c90453af8fa2224a9d6c70b0e224eae31686210ad94df628d937ca7530d1c3bd53a78bf6162c31e53a591de4d2a9d1c3290d7a1d829c3c50d067614943cb836122de1e343c78625270d4dfe19d937ea73b02c49ce53a183e60364339836504994e7e327877ca73b02b4014539b89c611229ccc445272f16341d9488d90361d823edc2770fb622329cac6dd024e0b5a9a2c51f26894e4e1b69391a2661d8a9c7c33b0f5214343b7485590aa10b29c6c32922aa1d829c5c84310094dfe286937ea71316ec0eb53878b6e04929c2d1210ef94e0e0ef9094a703073c0688246a6ff1eb49b3537d8dc61dea9bdc5c9215d4de610e93778b1e06e29bac32f0a12181c3b15373879615b29b8c6af05314dbe0df82aca6db041414d536b80ea00a28abc64f22ad4ce62a99338a6d320b442253678c6245ba9b2c633016a088a9b1c0d923f54d8603d917ca2af455c3be535f8c26226c90a82089063094c0df8831105a08d29aec35106a62c129adc3530ef64d668918174a6af027c0ce821ca6ab043c0b35155a2aa) (ReplayFast.packedGroup 6 0x524e385856ca5fb07dc97e54918e024a7aa47c51d02e952361a28174a9174bfc67d548986be0c6aa43c1350a3a05caa42c4e908854f5630893d4a907027c9625481874a165aa3fc56d28f60744169547d861e0892a3dc6fb0e0a15b2a3cc6570cba15b2738c25b1ce151de293845ca8eb07cc10f465f8782128232cc6590cbe15b29afc32f26bd4a261ea9288a3531d4c8d4546b8a463c7a2b8c5a10ae150de1919436a4970f949254f8587be3e129cfc351273d484e20a9212912f15cc44b444b8afe112a9aac32726a946160339184a52b01cc94a530b80b64c2a1bfc73d06fd09660c98258903b064c40e47c983221f223e7c1910f9d104e1c5841283e306440f8546586564daa9a8c51f26a14bd61a692f4a8b3148c93954578a463c8a773c3391dcd3b3e1978ece9d9b14b476654558a164b12980c03f2601512e2db9458a74714049d152678b66499a928c3f124a144ee01e913aa88b01b490348a380ce228a970c52f25c139ae2c88e6aa8870e44a324ffd80a63ff29ebc33527ad0ec620183b091cf01f4473520f80a6483aa1dc353224a448428f935102e61b74093849ea6e313e42338536a6d7141ca1d5139a32244e410e535186a61dea9a3c32f0a121fdc472816726e244ba97fc50125f304441978166a5eb146c9a352ed8df61c1430f52e58a4a0d843c652e186c6039c0bf5213a5da11128edc25d012d47063d191b0a2b714b41b380d70f224efc21e4fa1a81a3c9e3e28ce49e4b050c97a4f238a1614f2152d1210ef20a944244f1f88ba136c29e4f198a3a04bc0b94efd8a321d4c29b91a9113a192489291fb1df302ec0ba4ef5882a143c31d84489ddb14c41b3878c9dcf1b2c3b64ee38cc246f204bc249049a025c9b54edf866e4d4414b4ed586464d32767c50902d13b3633686fd0f113ac60b487ff11de1d8a74bc63b0ee13a36333856c9d171f740ba4e7b86ca198c3c542cb8dfa0b2a73bc3670a6246f43c6865b059510f61b392e088730d041b542b3887210f427942b185660bd41584e7380b63e82735c051076939662c384a29ca700fc2c083a0929304bc0988b32901f057c0b0880e912f167439285d2889709c40d341c9a3b60722015c02b1cb2112c0389468902702d431e444ba89600ac2258e528be7057c0b08947129200a2225c4f109ce015e0758458805700ac2f9844a8057003c0a8804d1dbe00ac1f68ee68057015c7788ecf112e3b8c00781510056015c4368ef11d8a204c77a92f901d63a32409c5b3001e054418a830b102611541234897801e0544778805710da017476d8e6b1d8a51142d788130452225a735c5b51d7e3c02524c0eb02a1225e2d6915a9027005400b85830606137c2fd86870ada19d4a3a863d016e18fa220c10f02c5015e0408ef100ae11041e991391dfa110402b8ef107a644e478c83ed1e5111062208eec901f065402580288fc3163402692e48883015c4098441009a012c024886d1d6a3b7c5248e9701d63a3402c80850fc245b44068e730741110602b8813101e225c1c8946510da39dc77887e122da1102407c89707225194409805710da058405c81ff1cd6069440787e31cef021402d805901d63a2a735cef102c202e410d8eb49027015c4098ef0912f015c77888970bf639aa739c115034d39ae4368ef102c23b8c02e859f102602143f087e322da203445b8e6b088202e4026804914923b7c74b85d1242644ec33b87231df248cca3544418842110477391c11dbd39ae4368ef103fe086c0d28eb490270584015803300623b7c75a8441043602e202bc86d02a25154a2b807500ae3c8c4098e731d9a4bfc76a4813a8aa3c8c7768e770b4221b48eb8ee280af3bb4a2a94571cf6054402b800f10da3ac440987e31cd60212758c86d28aa515c73d8eb10b3e475c73bc02d1ced3ac6436945528ae3c7c778815100e601d47668eb124423c942db94591e4d3c7e06881509cf7510c79483e71e3d39ae0168e6b1cf551d6a399459024951ce273830b062213b435687670f1951662fd87810d1219d2791cf2307ce0f847944f239e460fe478f54579fea5156040815100ee03c28b4d1690ec521b6778929b28aa515ca2c944f02a201f494d945528b2513c0a8945700ea21b2a2cceed03ca3ad2436d45509e2139c4368460a8ab515472c486da536515c2dd8edb233e4a6c7558eed03ca3ad42c7944f02a2003c43681531d2d4a6e94d944f28b151c616f814aa8df1b14356544f809651ba94dd4551d9e395a75fc5831d7d3b3e2da85831db63c0475fc741289d395e7628eb503be396272ace571caa399a759c71305b51f4e3e9929a9caf395c76781df1d7d395e0f181e51d65395672b81e11ca951be2c7821b036d49f639c927ca8db047414e546b8606137c32186410b161dbaa2ad45528d303bc0a8545589e2139c0359454a8cf010c08e546582be05840cb807d0051518e03c82c103a9518628f8174a8870f84a214e83809e3a0a2b8c57103c61742a2fc5cf22ba48baa2ec509065e1d8aa2dd12706dd4bbe03e92eea8b313c4273815128b25154078545981a60542a2bcec503c63bb2a2ac07108b14d1628f9345224646e2978c3e125fd394e0a892f101a6394a978c0bb01e139be37f849a9cd7057c0178e6f25e239aaa29c47f255151461c88456a89f1a342f4544d8f261dbaa25c4f109ce)))) (q (q (ReplayFast.packedGroup 6 0x49c0de82d0a6e7117422d841b26e555661af955894af295c52d8028ac3b361cb0dc4ab1b214c7eb0b931f0529586620b8448a667147c1a9912522424cca9e4c3612791585e14a85930531585636e84a4ac270d7c16955db80f6053232bc41508ba195caed548984b65222b08c297063606740f58208ac1f14143088764ac1b0a5c2c78aaeac1720143f9815aac1323ec3bf560781fa0472b02d37d11f6202478c5603a2424d42b00d4f1041954261a888292a114ebe0a195aa838b0d1c1b841c3838a070c9d755ff80e6051aa8cd519040d52461a49121107e524442455fd8f3e5582afdc34929ed54660829518abf314ac0bf55f78e020b52afac5e50e9957ce1b891472b9957c6899912ea603109498055ef82224e92af6c52f24e557ae2de8718abd30f2c22b55e786920d446ac55e58f3257049e855e386ea23eaaf0c35b0f460e12aefd4f1040d568e3ff95a2abbb0d3c1a88b80abb30d6caec55db88ba19742b6861f0b22110aaecc7a32a49575e71f95d5897e385aacbc5af2b2d570633395c0ab9b140cae653838d3a1f4a7aecf5d20ee4e0c7b44f5d9eba078c0f29068aba74e2484e55d18a06573e19095cd8222059aac3c19d2b0d0a061878281043d54a63aa8eed237a14c42db9528ab970754847534fa69e0e12ae4c755066e527410f84df051a1dca9e2c3492789571e07795c59eda42740ef9080ab430cdc13d95a09ebb3d6c0f08f5cab87049c9705579866e06acabc55c18cda5082adfc3370d9e18dc3b655bd8b6a17a2addc64927c956e61979134ab6f0f0c22d55b58bb21d2aad9c4730df21b14a6a54cda75653342b655b1a37a5264ad7c7370f89486e1a9851f24364f92ad6c3d91ef955ce1a99572aa1f0cbca8755ab84b60b42ad4cf6d2b4f40440a9904aab4b4494aa94eb1865e142475855a391de1d92ad0c2150635567e345845aab3b454489a559b80da051aaccd1cd0bd2565e2d88790ab2b0f04ac9c52708ad56463fb8eceaa8f0c3c10e54c58a4e53128f9d1f32a8d563e0df8d52ab1b047414a558b8c92116aac4c5e9239a16c43c55587820a0a529d2c32f226a1ffc9d24e8d8a5a3b34746878eab0b14741a992f5026a486a3f8c32f0fe244d2ac1c83f0fe95606476837525fd3d7e0df8f5eaaff096c38082d2aafb01b40a6557b90860ac2abcc041043955de8458404aaeb1b743bf557383e6091c8a980bb0c925594a305571835a3b7aab7d38927f21e2aab6c06f257d55ae12682470b7655a60379264aacf448c9cf5565a2464f92ab1c6dd0c921de2a64c365299155863808eecaabf3db4a52909caabb146c9cf554183e65502aadc363226d55061b19540aab31c1c0a182d4aaaf04b41575555898e12f470c554ba712552aaa9c51f2371554628284290ec5553e8da849caa9b4fe48b981d500f21282aa5d17327e2116aaa4c3670f365492a9dc25b2a161ff43ac953aa98f0414a63554782621bc415848bd8a620d9c45e554586461d82aa1c7130f215506332917aaa7f18c43d38ee6aa3f1924a8f553da566058a9e2c6e527895246a488778aa77096c3fe835d0eb651faa9cc0bb02dd54de2db8720aa6b179420655338cde4692a64c66f0cd25322a98c633044139de8de86551ced54be1e18406a98b531424e552d8836199c302552b8782101aa94d1410249549e0ce82969f37027c11248bd917a3e6ca4c55258cc253faa91c52d24e554863178770aa3f02ec939551d8782116aa8dc3990861476e183830f23b54cce9a8933302e5545e29786652a2d54660ce829aaa2f039c93955158336532aa61c1f306ca198c73d94c30b7e454aa89c663237946269f2918928c1544621590eaaa1f23943fb85091d9e1d8c04f860725494e6e26b939aa9a319cca68550d8eb607dc18d550b866e06b43668296aa130a9411a55078856379aa82c70129b9540e30981ed041154069599134a9ff14b43c754fd8f36485a071c8010ec9032607180c8a9f707ac10f54f98a121d8aa7bc2511091524617c822d05593c9ea488f26a54f23943b140e581ca4a9aa7ac15f04ba44daa79c509065e53cc0b340e18bc61b343a440db81c2036aa79d151225d505ea0b94f1904a1feaa77c07903b153b62558e18a9d71b4414c54e9868a539ea2d8f18a9cb449c0ba54e386860d14586427f866e0c3c13f821c917b077445e807508793e6e7cd88bd00f205faa70c6392901537e0df908ea9bb14b43c654db861e0c0418a80c6a9b30c3c180829681b7036c01454d79a9204bc59754d584be1ab23e9c7d322752abe14b8299009e06da4c6c98d132215b2555caab155e15b2a69c613187153461b294cf81ce45da960c6ff2581533620d8604a997097401454c9866e44dc8a6825f0ad9531e357829ca9271c44a4954c589d2115aa61c249297a093220bc417083207f2a60c3650eae1c4438580c6a97f013420740c7a29a031c18d527f809649faa5cc343297152f603a9264a977451c1b954b9868231e2a5bc25f063552d61c78391080952ce2a9854f0e3952c6a3e829ca95f0c6c8a681f70ad951461c99450a93b0cdca4e54ad80f222f2a55c1ad044152a6010814ca94f06fc84e54a580de075289fc1f3066e00ac89f821ca9470be411a54a1813607f2a4fc1ab0441527610f949b84f60c6aa4cc53106ce1e42a4bc6c1119a21f2a4ac66f0ad9) (q (ReplayFast.packedGroup 6 0xd34b2357858d5e5a42b5fc35d2d7d5e0e5ec819f18a95a86b508c588da72f645ed8bdd0d6e184c3695781ad663162bbfd33d27961db2b05c34d0a3e04b4b058172aefb1c1c0a4570f86aa5c3abbdc3352e230d54b88577983da20c2bbbc2532d215dd6118909caee70c7413b5771855205cabb7c14325c1169e2d385ab0ef15db61e6807eaed70c741b8576986461d8a8aad1552ea95d7e37c975eaecf11cc27957658df211cc24d57638d5e1d0abb0c6f90e064eaabafc7030c3d5d761cc8d86a39f16f48e7575baaa61b9440288432aad5d661a583531ab15d5e0f68325103d555e1299556aeab0ca43b250f986a65812369d0f90da643eaba9c823103e09b41045673a2b217ecb8554d3a9a637fc62c86151c81534eb39861129a559ceb398c549d2f0cec74b5751a9764d52ba7c43928620ac2ba6c33b0d861dbaba5c33b06355d261158848ae8f08742fd97458b1e18f2b48c3272d225a9aba1ce3f096638aaba0d25526a95cfe3808790a6af094c19381f316fe043c09696df0fea20d4220935704e55cf63038220a6870d249a1573b821e09e2b9cc6b519f55cde1938835107621241ba84cf26a920ce08783272e6609cc2678832ae6b457c9aa424384a6090ab99c327021e5a6eb4d9354ae631ae470d572f8a5a15b4a49866d0f215b6621c96d910ad5cb647888588d571aac23a8266ae575a2c3b656bd86ae0cccb5e5729a44a47fa893c353224d5c9e13182d2a5b3135c96c565d868e5972b92c4770d595c8e1a696470de204c48fa543584a650d2b90c36301ce50bab8fc75904ca0c6ab8ecd0f268a3352b8dd12522424622b84c3272e123902220c32708815c0eb818d54ad47094cb5156478a36591aa48c25329215c661e0840cae2f0ca49ea5715ad4e45449d15713a5664d52b88c7ab2e1f0b841c256dd85f20944b6e570d870642cab48c1192d215c2e2a78674adab04c4b6a56c19c925a3cb605709821e44d2b83d6a72d52386ab51c10f064e1424b519134a9231d4c3729490ae0b5ab46615703ad66355ab80c62f0ed55bfe1a083471ab15bf616596f18a1e5bc2b7dc51d1c615be63038680adef0e0c7d456f58c0e4fcab79c83f10920aac0f581bd048d5bc631a96ef8d921daaaa1c3612a85002628787710ede188c31a8008addb16cc2b656eb8a1e18bc96256e985fe0b52b73c7951dc553c63c99560a6d74ef4a78936a906720e441956e5abce31e41a68cc484d7181c30a877119e9081e1358206adc70d8438096e18f3e1e3288ec3550f3e1c0488e550586c25412b6fc34b107e4494155816f037a02ec12354dd86c21c043cf94dc84831e6cab0409b8482026ab6ec2d3037a08d2b6dcc572d675accb5456d9907e21240f592e101ce049c12381bd05555b5e3cf8ce4adab0d3437891f525e91dde32486dd0eed1b4e2c586d2ada7043c13b56d1843a5b3e2c796c4858f0b1c12356cd84c20c6ab65c1f322965b2610f804b2d8f16240dc41e583ca42bab62c04503715b0e58f914916f95b0668991491c8d5afe892912126660c3c8c456bd83e623c447a880323115aae28496ab1c7d0bde08787f08477573467d423784760bdc11b56bba06e0882b5cc58904415ade33d8762ad6b181c223561f869e587ab59c7ff11de4522b58c6af0e8d5abeb538c40ad5b142466096abad1a4522b54c50926a952f62da94bcad4f0c9c281811902cd4eee2848119277523c619785090fee2394478518986a64622b52c7f526a95a8e3fc87ff107223bc1398763033a181c10f56a1a7463102a43c34b290d23c676788f10ec55a7e1b786af2be158ee1b1963aad3b1fdc0b3503780a640dab4dc7f9107209ca9c5c1350a3a0abc9c58172ad3320e4402569783d62122b4ac22f10915a4e1ab8384ad23457c13b568f8a125a36476837526a94e36284938cab47142419795a31d9d5a2e111821f00964af2b44c04b00920a52b43d5532d0b4954a325603ac06215aa4ac66929295a0e14c804f052d5a063cc8ce4acff147c1a98172a8c30d4ca30567d808e111aaaad5551b7e12fc6e9567b8ab617a2893c36f224e554ab3cc66524e559dea4c82c5087959d6b2f960cace718646fd56718a62039cb37c4150ce61172b36c3c708194db6357936c872f0e5c21a566b8b12161414d56698782553ab33cffd088d553e293954eacc3039cb305665826204b45b856638c9202ec12556618cca092a9f5d3eb0495482609f9208acbf162c31f565da2321df29edc1f927b5596e0cc8197049159660e7920900e6092ab19c0e52c65595e3eb8680acab14a43c85653a16241bc1028fa8aca34e2c1555359a7ca0d4c28f9358ac9f07947b0564d852a585c0db564b9822316c9a28c56ac93163c31f56478de21dfaaf1d5e30ef9591612d86cd0d8a51fa929c75b24a5590e33586710ad959062c185e90ab218fab1fd1212b761d4c1a591252242518415380bb109207ac126563d827e04e4014563b81ce4b84b1cd63100f2091ab1bc2992c6b0a5c02791beac67092ca1381cf00510a9e1a6851f26a20a9c0b954b78eb252dab18c24d048e51362dd9264a6230ce4365944c8137026c988562f887a126422d562d897e3832a94c50f0ee2188ca94562b837e3ffab08c6072c2158a62598cb4ac4f12cc6c8562588ea13cab11c20520dd588618f8370ac3f4494414816f0466) (ReplayFast.packedGroup 6 0xd5c06c810f025a09ccb998835099e5bca006c96506662acc41981e9030200343aa89b10ee24c741ab80d903e60c6cb18824700364a1c35288df0edd1dc64b2818103d220cc559800d1d2e0ccc4fb8b2f1a665ecc28387f5224a518405d877106ae07cc8fd83852f3e091c10f82e9250e18dc0e588df2e991dc60f48181165e5d644b288331566003474b97b30fea449478c8d490a4e0ccc3b8400d8666003498e835703e64d5cb5e96a2a63b4c74b058b0ca63b193cae9400d83fe27c44fa8b2f1aae0034b5e8c7892cb2acc41981e90302259419a977f023e043c845931d1821422e0cf8ff092cb422c4b2931dac162be2845cd571822184c0cf93cc956707a40c08ab306662e741298ae5064e043caa98803224a1fdcbd6913517b92ace0f48833173a094c0c08ae52eb20c9c3a9908b2f0e5a641ab80d92de60cd4bd6483383d206045594831a29e452236dd6e50db62f7c62d8cc51ab2209e0cf81ed04a620ca36dd08b0db6209c98e8b0c904f0c9c3a9864f27b2209cb058c10904f0c9c0cf81ed10625cd43038209104e0dd4bdb53d995f25de459746dbaf4a1b6c98ed60b18f11b6e36d8c591316263c00646db8c9e0c9c3a986db03da20c46ab508b95ca2e3c5c9977117392ace7218bd916f6582c6a941e983020d540f48d0d1a262e5458f931d0eaa0cd4bbd89b1070a343c2e4908b18de0364be08ab3180209ac9f1908521c54c766868d110a3e2e549ec83332d7a5c3c6378d0f0c9e4e7c2e490e511ea437c98e94f8a7b334446868c01113623b41ba948a84770cac11d46db8c9e0cac9ec426d9ffa4f2c36d844683d307a4bbd826d2b3b391c15ac4bf1c3909b61aa81e90eaa0cd41c2959d0302575cbbd8e972d8226c4559826d0b92422c15a4ab381b25ce24d8c4df2dea21b215ace9706aa0cd41c2875503022c344d889b5193e0d4c28f90f90a0e32d49aa979f0fea4494890946102e61df43bd80bb024e192436e82b525760c3c97782da84db1d4c0c083552bae07a4bbd83352b3a3a5cb608327070a1d545be8ab7156637f41a9851f021e141c9aa979f0fea449478c946102e638b405d81270a4e0ad40f581f703e62124bb68cc10c6e047c3278ff1201a09b491b86d7201d5b065ef8ae5177a0d4c28f850726aa1fd4892912128c24e7c3be80bb172619248bb559d83d20cd4bbf977b2b3a5aacb6096c3897e3102b60c19f2101422e32790e52116437ab55d77b2f42043cb55559d97b612fc5e441e9abae07a419988172f0125960cf97a8902f0b8485c4441a66a400a0f4d5d706aa5c3cbe1818112ca5674b6096c3033a5c1cb8280d92d7a07ccab98e452e3606f42e487f5102e07a422080812f8b027c07857078a3e4e7c47a87f72e0d5b0e28f96c32e0a07cc10e971b013e1fd422056c38c9e4e7c47a88f90fee53e43eb84411c8a027c2e496f9044156761938b7f2d86043cace496583fe2f7c572896512c22f7400696bd17255f0eb8795d72f035a64bc097a9a1024f347fe93cb0db6111ca695781833e5e04bd05699864e2e3c5ee810f2f51575e0c095d72d315e7e19a8755033a5e7c02597352e66003c10a825102a20c6aaebd77b2bad5db619a876d27e6136c22e82f30ce90ad610e821f01de181c436831b04c20ad4bb6939ca66f4cdcb5357c183a219c41255735866a043c193876d27e61abc27a973504f15aae08f8ff0ad335a6472082ff2e1e5aaabd2cae515f22c345bf819f26bf07b49af569986aa5e9472082e12d55582e129810f2d3259440ef960aad33094c193810f2aa65a64139565186a604b4b28400d8c9e0c9c9f288f511f61fdc47288091d9e44d49ea9461011e045c08580ab017e0032901d1cd0b5e480abdcc11f1fe55cf668784bf19f553e619787f711ca3b3ca7c809f2e7946be8d78802ae53094caab883f2f595c0e6aa96db897e34fab56c38506665ee4b6d88212d595b6e6ab810f025a5ca2410d70310425b6abdfc4b31c5d5d5628493550fea1ffc89288ef1e324524716482183da0c9c1a482530ea21424309884910421fd4471975504e244d2bdec6b92d215eee9cf914f27a94e3635b938caf732df4b598b7eaf6f5a9c69f47718a3e31e49cf88f511f61fdc40497b328c210543b880bb0daa117431185b90ce95eb63fa88352f595ed667d84bd19d95ca68019729207d5ece69997b18a0e4d52bd7c327021e141cb4e57ad864e043c9aa827709ea1abc3b75651aca2554abd5d125107e21240b7822b05555a8eb518b2eaee3193c28f8253069a1d4cbab81ed11ea200cbb857a9a26a454444d57a7a29e1d8abd2ce4316f63434b8493330fe95e8e284968d11355dc6415877f2ee208d238fc2532ead0046008801303fa1c7abd0cd0f033e315ab9cc1f32e630c6c15a82468da72e543698b8ea9af5994a6b51598b064562993d3272e623442993c6b72e7100860108261264d563e65f958f17b13e4633f90d69e8f3d1c0ac8f90af3f4af40dc858f0ed95e760dc801b0aa6099abcdd001202e07847f9579988aa1012bcbc19b004a00740a482daaf2b18dcbc9c6c90ed954a60ae8757229a54a2bc8c35b066a56242c285830ed95e3e67d84ab1a094e2e129834b27155e360df94a326dd574e87281bf2ba55e2e572827516f95b7e09696deaf13078c84e508ba11647342c2876caf0f2b940968b9cac8f))) (q (ReplayFast.packedGroup 6 0x313abffc0eb25894c1e14b930705295ff61968760aff70cac0b457f985fa0b52bfbca35094e28ca4f2ca3513ca291cac28918a54f0c8c9534c09a8ca3022bfad2b302d15fce7b381df21255fc628b85190a2a2de2bf7c4e508b15fb68a888a0afd70d1478c57e980f2481abf3c7f71d9e027c19b8223061e4d1a88fd3471d9e0c3c88f57e5868a471a230c52708c15f8e473845aafc3149c24e57df80f60f428bcd1790a6d5f762e0856cafb713142618de0afb351dc1e850c9a17e0f6c86457d58d9a5f52bebd4b1075d5f560d68596a99b15b40fb94ccafa73da47b183d91ec95f462a783d0af9f0cac0b357cd86721dcabe5c51727515f2620e8458af8f0c1c17e8296899b145c1a384ccaf430654bd057c39eba526c7778e5b2f7f078c76453f180ea4fc2bdbc4e509de115abd9c58d00a952260ae9488af5b02dca588446af570e542b3855d0e32126aaf4c5272bd15ea628b8536af4b0c840b457a18332087abcfc4f909ee35dabcdc32303895e462c78644af174c3c22357878c0e00aa9f8d3f1257e4beabc0d6fd0d255de62c28589052d5dc625c8daeaedb049c24e5755897232caba1c4b9095e3612b9cc4b92e6b12bc70957298972363ab84c4b91c5152c602994b085030cdc140570787061efab82c33928421dcaa54c4d72951256e25c895aadb3143c22156c1823a59325fec55317f9595e0ee849a8fbb0c1c14e41718a321f740b85511816600a2995c58f2655511e2a79446a95f0cdca5747838cc214b43c196d924e5532ea8890f2a4ef1fdc0b448639afe519461247838f0619848ad96c08f0714cc33096d90f461e0ca4c81888f07198422d879b0f461e54296945108ba13c420d841d2b6e0f141e0965708021a4c04487570f06218ca658189087a49dc8df829aacaf03c40c48367293210f493b92472cae1c7435097050535595e12d870b2716595c19b85e1297e02e2778c7f728c939fe73f8ef0a99706542c794cb0c894d4e19b9352ae0b15a402580b900520cdc109971ea9970cdc10a81ab29955bf62c683acadeb0bf414e56f380860a72b72c3610e165c9ab6cc0d72d8314cc3d18188a2f345e40b954e5868a5392a4dc28529353fee3ab825b1ff552c619b804d00a252c2b56c30f2d570c0414e56a3a11e3d840f190aead330f442ad8478acaf15b436881950535575e26284b90986370aae9c4050b1a19126c0c4fb09f23602ac7d14d2997532c18d5529a2660dcaa75c55b0a9e1b42a54c4db08ad2236191888ca917131425c8b6a9dab3b54191881aa7b31864a1b53cd898a12e46c553bd8a3205c29b7c34926dd4ece330852d00d65144014538b85321a847fc536b895e462626284b91c21451e7b0815920053fe6b0b94ea956712bc2628d9493630064a544965a24244940f9835d2311236eb538835a4aa521a419c34f2f5520aea3291472c41209e1a38821a2324df2369c5670aaa1b5a352c3672a510026766852d0012188c8d6429fa2324e7a13ac3632db109ae1a383451701002600496fd05fa1e32008c0a90c2a4daa006c00d19ca14b41ad878d03020044686827504d6300213acb9518de2c7c1ad8333070a4adc13a82e923760b14682812f209509d61ad82e1049e0a7c66a94d7037e40ea135c181163e3394637834f172a274c4eb852d236219b4333864906b61e34195827519aa06fc352882b1046239444d8d11066a09ac09293bd0a1e02a467a4275a3764f2468284b31a1d0046006835b106a14b40c0878d00220ccc1c282e9053e093ca6b904a802300440068ce50a5a060441a883306b60ba413a83352d5909d61ad878d0dba1b4c174956f1362209c4108274904f5dfcbc8811f021e5e6a410c34f1042355c4138c588da70ba45728b9d17261b4c1a483352e5100460068ce50a5a46c4333818106b620d4ab7878d0eae093c0a594d700220df481f40118296535c36e88db070a3aac81d87390022410c0d981e12065236e5728b9d27162f4a41ac00d0a5a4f248dd883319ca06041ad878d0dba25941998385058a20d47fc88db2f22047c0878ab326af17248044ab39c5a04bc7f548db95661724bdf86b70e5a236c4729148a26b0d3c78c4ab399820d3c5594ff996e212cc5be496590660034672852d03024f244b28ff9066a46ec89a8af92f162dfa7fcc00d19ca14b40c08833279225948dd89b1226a5dfcbc8811f021e5aac2e48ff9033e4c7662584a9188144d689a834f04eb2fbc6618275198144d655997552f7d2acebaa8e4493632be4bc58b7d033e2dfc2e4810f2efe5e4408f8ff892cb46ec41acbd309662f6a419c00d19ca32fc29691b103022dec1a78bd906b61e3436e86491066354cac7825326de2104422883f0fee20b43528c5506665eb4b844833801a14b48dd93c92e851b6eb2b88f883d306f4ab9400d801a1b6c60081811a1a344c5ca81e919aa2c7cbac851f2aa6202447d877118de03649d991fa8ee3554c403882d0c9e06fca5196508db700340c08d0d1a262e540f48cd5163e5d6428f9553100e202441688fb0db631bc06c93b327d51b6e32793ec8d4b07b411a423b8fee08ea006c1e9030220cc0068bdf17023564bac86a506661dc4129812d0db60aaa3b8c1bd037e33141ab80d923a51b6e0878327108220fc3fb97ad226a3922352cbdf18b6067c6ac825303022e04bac83270db6) (q (ReplayFast.packedGroup 6 0x3bac33d86490c0e0e4478d806b0eb61d640ca856d1dc21a4c21283c31b69232e23e8de88af71d042f4446f8eb61d54bc8403d9dd60edc3ad84ef09ca1d5c730803d0b5e11bc33a80d908b111be3458f02807b3b8401e8425084e11bc79a944f1d0911be7308ee1007a109c465403d9dde3c6c2bd88bb1cc23b841db806b0dbe3e4c01e922f10ca21a48e2888b23d211bc33f8ed28af73bbc730857b11970edc27784e508b200f67c98e791d9200f40f180e91cb515ee7308ee1007a256434c8677119601ac3ac8ef31dde3a3c2bd8e8712aa3e4c43287231d9247140f191e71cb63b7424391ab255a47524acce610d123c0a4aac59f0aea517a465c063251122ee3ad87552e891b7e27797ee871316bcbdb403d9dc23c6c1c4806b0eb61d643aa8757032a2eec01e88cb0af622ec2c4895d084a2eb45e1895912aa2f141cf856d10ca16642ee85af0b62176c5e08bbf0cf6182479f86df114d257645d858911962eec78d806b032a25743ac87550da21cfc782495d8eb61d643aa8f311cbe120c7518bcf12ba18442b685db179522ee4658bbb007a3c6c03587551176164c5d7859f1cda3cc42418bcf177218449544e6da10645747534baf9e563ce42128483177122ee465857b177600f478d838900d61d6c3ac87550eae065445d8baf1e5610945e1895912aa2f141cf8bbf0c1215b4432867b0b32204479b88a723c616dc7688f3b0dd6493a5d7c8bb11963c6c77584250cfe2efa45dcbbb00d619dc5d78677119615ec5dd803d1e360edc0358759032a3cac2128bad12b20e7c2048869008a22ec0db81ff0c3651e479b48cb97763c6c035875b0eaa232c796858f0c7a19dc7368f2b175f167ca2948cb97760edc035875b0eb20654744859307b611fc5d7895d11953a265dd83b700d63a242e2840508fe2eba744cbbb1e3601ac7908e8909062ebc4ae8ef30eb61d643aa8195289e163c742856d0bb618f2790c42702222ee2789d1e32f6d3a9e2cf867f24d93a2679e944f1d113a8e5e18959177215b435a85dd1781397e23e8bae97772eec72f93291e093a1e01c98669cdb1a347994bbb9cbe2eec2138425265239f4a278f069ccb03bc7434bbb9e362eec5dc4e61876e5eda5ddcf1b12b201ac5d683b70eb61d6427284eb032a10142c4856d0bba16c45e0849b09522eea72fcf1b076e01ac7518e5f175a3a7c5dc840708fa46ac7534e5f884a109c752944f1cd9232ec0e856c87db1794a5a43db8b260f6a1f0c04f26050f6e3ac87550da101ae1e9806b250246441f688cb07c20f6c78b48cb9cca0f5472f43ed80d60f4c94091911196398478983ed1e414a061e9930f1e3713bc26e8445289e110a035d28100d6139446584ef08b1232e1e988cb24526192465d85f2fba0f4cc37930f1e35231ebee8eee8fcf231c46588a70fce002c055586fb0be0f4c1fc930f1e2d6196c2f83d330c9617ec2f83eb07e60f4c9148e64b0bf5f74c378e6907a648a2beec1950b125bb2af5c03321054c263ad875907225f72754c67d1ded3a56029815702b23aa49848e94a6171d643ab95ea9f0b616c7c285731df53e1677583f930be174244bd30b30b6016c772889730e23bea44bc573112e3bfc2db8ef71f0a3baac38c5950eb21d5414686d8a617616c02d88b3238a4c2c77b85b925563b92985d30b1d1e22dc3f1805b010a00b40758e788a7f1f7c3f191c5116e479c29f84870e461c6ac37c3ed1e5561b63e08744a5e7016c979586ba462479ab76c75b0eb20e44b7651cf8722473ac34c02d005e39b2c33c42b073d61969878e5eb0c73bdcc30c67d1dd5617e33e8ee530bb16e477b585b8eb61d640ca838f0b2a15b21cdc57908fa10941cd58598f6a0b8cb49585788ce18448b4585588fa15f43605853891216a437a58518b42174ac27c5af0d1617aa0e4c5a103910b1e18782c6b09b193c8d454c98eae53229dbc3390a1a4eda46ec8dd225d5b861ad96e0b09701b494b584985422044927584782b240828f3c5ad23cd43fe1f483dd21fd06a601f81a8b08b42d423e90a8b0871cd439c90b8b0831474c16583f91ca5172a80c3232a014ff61a3851b27fa5e6ac1ec7f72b71446688c93a8af075e0c6864f659ec60f5c7b251a78a3214dc8d39350b077067c837583989723712c1bc4c3097a386ac1ac4e10a7947768ee8c2cb06701bc0ec534f86664d3ac18c0b5044160be19a876cad6b227c3fb88e51d9e517404f96b4b05b56e492a8172b0574d5492a8f18b053094cb6a51db84be590c8ed53918646184c9c89620b04f1eac9f958258d965f32c11c62f0f2a1daa004c7930011608619a87af2a41607e1b2878ab03b1774202581b8f3246ea429c75303da214c9cf5819864e059ac0bc07528795f66bec845aa19343241f983e7217555fe16f957ea99f0d8ca67579586765e52225c03b089550b6193942ca7b7037c9ed572584ca5c92c0ac3150056181c1818222b02700c483a532583c64c9277ec3531df9025eb2d8096854b0d34152541f8a3e507a7cbc0731f2d45a627d9168a7d301ec9f4569dad3a2162c08c4c3301f12e46b4580d89723212bfac3212fe95c7e0af971ea4ef49dc40155718b0a55c2c05c4af098612e46de4c81868e0d0c1a08c809f93471c7e48858b0130d1cb1058078a5e035c9395805898612e45d75803895e38eac00c4c5095e) (ReplayFast.packedGroup 6 0xe3c883832f0a12027c4e584d114c6111c7ce86070c921a244608ac689a3272c2b5838f220e25543dc85090eba155400b80a909a226545638777126e146429b889f11ca53e4a2e81b90c0e1e0cb8397e69397027c2b5838f12aa1ee4465850907220e4c52e89cb225e23b444185370a26512420349cb8ad625543dc8a5709a20e3c78a8f17220e1d742ae85670d6a1adc2888a7d139645043c185270e2e2a4453886e32209295e2b5895514ae1ee252ec38f220e1d741c884471f3a1a243e2838321d51346197850930ae4f5430884d110a9295e25b8a4e92ab0e3c8838f171e2a2f123dcc56b156e1d742aa8567071e29dc36886b5220515ae2b588ca8eef0e441c9852f12a915ae2b58391071e101c3bb80ed1f9d1dde1c8838f080a1ddc2f2856b1786216419787a10f72295caf78a91038a283a52bcad9038a287a2b5c38f072210143bb85e50ad62adcaf78a768eef0e3c1c884050aba15542f4856b071e0e44202840714ae1ddc463c50b118d1dde0138017023a1d742b18555071e18f43bb8a5d14fa2efc088902701de10a47c74777804e005c08e832f071e1ddc3ff88ef27aa293c08888bb20091dde767809f25fe293c5df877694af1d742b1855d0aaa009c00f80170ace0e3c0118aab1cc218f452b8bbf0c22442c3a090ee9cc3158c2ae85550ace0e3c53b92ff0ffe23bca2e889b0c0e4a4c4c647778a460e3c73f8e610852442c78e87769cc30e3c7dd8e810eed2f0e1c78bc2978b14e43bbc53b228115ae2b5877697871fdc4728a391d9e517404f8607088e4bfc527456b871e0e4420284070a26146428b8bc3178a179472f856b0722009c00b839300464ecc22c4e5fa8720e44bd5814312852f16289839507222f0c24d838f080a15742aa98430bd12f0e28a85190a260e441c9895512511dde3bb8a83895e12e45384a33898a12bc54e495d94e212b4541477787220e543bb895d118e135c24d8a3309722f062628a8294671bfc25c8a9092bb0e441ca895d149e29ac25b85291cde298a4aec38f072210141ca846712ba28cc90c4a39865e1fdc47295511d9d28ce2f286ff1599257646e8467072656542628ad90cc22b1a46ec4c514c51dde3ba8777071e0e4420285630aba0e4c2628a830bca29f42338a4f2b2a149c36a80d90ce91dde3bb832f0fee239446e477791ea0e4c1ca92190eee5652465c95d147214241c883951466232c29b85130a2a145c51a8a4709361bfc2628a3e946728cc197838f0fee2394767945d013e55443038447145928ce4ae8a3907220e4c1ca88031466129c51a85272fc2116409380bb01ae4ef448c4bbf884e10947584bbba2a251725d7c66108ad2eb63fb88e52b72120c897495d94660cbc0c38183141224641a292b325fd2566357810529e5255606b84589197227c3fb95b9022228ca464d5cd1465231e1c9838f284a1114303809f1d6122ee23e847f29e5225e1c8838f10cf0fdc1f290fc90370104a5f42bb85764b1a1fcc5fb0bfe0932042c54f0ab2190202cc05907f202123efc5770ba11c9620385ec8dbf4324be945cd865a184c27d87628b3b464405a8ffc8b330f5443393008aeb17ecb85863c8ae315c45ed8e3f0b96374a2b8c57117b2171c5d845718b9217346e8453fa2de14340c4446f807e0e821edc053007a510c98c403d807a3baa1dbc70309350e6e197881b28b90e2677284891dfd0c66034924480d701a434e924511921b0201ec06b007a03b436f403d807a0ffc914406b871201ac4638ee480d70e247728195007a16549848e5b1dba3a5401e985b206e396c0ca85952612171418c8edd051a0e241cd859900d6016c23780850fc622dc7c24389876e1d6c01e838f0eb216547898e5b071219dc1cd803d30b6166481b806b1de6513c45d8e79084200b41ed831923ad0f6e76486770eaa1d5c76e8f0320da1d0429987ba871300f4c2d83db07123bbc76e930502b23a621c4c3b7071239a21edc3db1cb617141db803d30b6170c1cd903700d61d5c02e83190ae214fc23780848a7f1f7cc24853e8ae30e6c7698ed7289e4bc473a43db8b8a0e6c01e985b206e16dc72d83190ae23b4c76c944f07b6492a2b8c03d206e171418c805d076e0e6c035846f1dba478444b446f807a165401783db289e3a941f08f0687b700f42ca802d30d20f8473e431981020c5c18c830d2f863b721cdc03d1ffa231427784dd0c0e02d4224403d87b65f74777819507b611bc98485930ade4a1c1cd803d1dd601ac33f8ee12bd645b445a8efb1dba0b0c77f859d0e4a173a237cee11dd60e6c035803d07b65f74777867f2bd645b445a85711d910e6e779839b1dd6513c77084271cf10e6e01e808107b65f742078f1b00d62eb41ed97dd007a06547778ef303c6163c9848ec8807b00f41cd97dd1dc90e6e1cd83db807a3b921cdc39b1dde396c1ed8ef307221d6c3ac81950b1e61742b643db9dc201ac2cd8eeb0cfa15d41ed85cf116a45b49178e65289e39e21edc3911e361d640ca872307b61cac3948f3d1e8222ec23785bd27550e6e4aa8eef1dc206541cd93090b263bec1cd8eeb084a19fc3038f1b12b21a4c465495988fa4bbc3328de887373bac1c8806b0eb61d640ca8ef70b7215b42c98ec90b423bec1cd872b22da22d47cf49559dd63c6c4aa85930cf619243038ee10d263bec21288ca92ab))))) (q (q (q (ReplayFast.packedGroup 6 0x2ecbe24a7d816a463253bc4fd0045296e01e821e947f0ce49da4011865600424f7c09315bd158e28b85191285155619a8799070911ee2b1855d0aaa0e441c7847b0ac617dc51f8395098a008a2b1c3950046158c2ae89290cea0e5401183910726036422c8527150524a63bb8928939f0c8c9ea49a18fee50b2494d23b0f3e0d6c12789a1095e24a24d0c79f19ca53744e7834b1341273e28c852d2dc21b743cf835b049e296c4028843132212bc4f79557139d2646198899094b746e478c89ee937b1e4ca8243f3812626f21f3c391071e0fcca0d83d907ce3dda1f9c391071e43f41f9910c94af0da40c44a158f065492504cef1113d27de0498ad293af0d9c12749a1869e26824dac36105c21c04b74970e932b0d3cc15499185c60e124b3c093127924b60cf892584a65cca44bc2dd124920ee1c883930a5a2eba2b3c03d210d06ee19d86310ed906e619d93668247143c52b402785fa5492011c023142a0dcc42c87f7004628541908896804728242ae8027003e005c5df8023136a048c0dc82e1023606ea0dcc1b9177e2f042b346d38f3200322b3cab70ace15542ae8563155628244b385e926ad06e65df8027002e046c0918bbf13ae1b4c4fb825303711b4e4eb8a0905c22adc49686d3201d1d7e3d7863127e506e60918023136a2efc4eb83271412157400f81b904ee24b455b82e10377259c0ec962b13ed06e60918023136a2efc4eb8555002e20ec1ba81bb156e0b840dc89f713220d240f59736837720e4474883b06ea2efc4eb8a09125a06ec3af95b926aa2af427a93f28ebf2efc4eb8a090f5e4e3455e41bb83762efc4eb83270c0e18c43af8abc932306ec1998bbf13ae0c9c504821f043a18c404f8abd0a1205aa0ddcbbf037524b635c8a768377155400b81bb1322275c504802712ce067c08d8ff08247265455e8335177e275c1938a090246296c3d786310eda4fcc27a81670da61fd4892892c94b72efc00685670aaa15742b18aab132a2af401189b5177e282401380170f322b0c33a864f0236406a091c995157a008c4da8bbf1412158c2ae8555004e005c2b3899114b62aac0068799158619d432781232019296e01189b503da265455e8335177e275c19387af304257841c28a5b15860cfc1aa94650ea6090c4fb492d8f6a5784b878385158627dc1ac9553125926563ae8994804726544b3833514fa2efc4eb8a090aaa009c00b802303720034c108a5b1786264405c819f0152046c7c44bc38c6251d25e0c027002e046a53ecbbf1412158c2ae8555004e005c2b38967070629f40498ab7157a1ebc55585e90b92046c80b4bbf977e0b8c1988027002e047453e8995153a0c1c1c24bbf956e12fc53b4bbba266260a410c34710412eb616e92ea95b30c8ca744aa38dce414a52ec33114b92a763658a9586720a62548c25b06c257da544c6610d29208618e8820906320c49a84a7d8f562652538c393071e18ec05a916294c7441c2158fc294bb096c16e829894ab0c8c21c4a1f84b60b74507c35505a128260888a769193024c0888a8888e30d84abf43959412295446485e5072a061c50f84bf141d0e5652a83950a4a11c252bc393071e50221cac3950a1a295a1caca55141223242f28391072a024c1908adf15a60d1c1b7882710ae2a8c290849d28765eac0a1893c94af2954504852311961a2c29e4a558a4617dc2b1855d07220e4c1c78a5708b2232c06c86750f3a14f4076840714a9295e504855d0aaa17a251ac50d0a4a1e5c29e4a0987220e3c20288c98bee23240c38a0891930e441c9852308b20c8405d85230bee0e441ca818312320d1446487f5224a5fac0b7976d146923262fb88c894ab14340498a42949f094c9dd49cb86ae474a2fbc5f707a6007c00b808a932b024c55e495d8a1a148429e49558a5213ca492c3312bc1237628c834b22f1232e29194508bef17dc1c8838f1ec9231e150871887e70fccad648c18c0e22eeac0945c912f573453b47b981d6116a049c09307a6007c00b808b01260e441c78f65012617de1f888968ad72eecadc4515afda5192288c1910326207a247c33130b1104e284885528b9024e0498413091e22ec53b448f918e024c19788bb149e123c42c81870306283c4c1892489a3200c198825b05ba4d1a211c0ed080d104e049856b0a12104c29b88bb0a26145428b8391072a29c4548849b0dfe2f02209c42308260e3cb5a44238126108c44f848f8fee2394767842b28b9108e2b588cb0a1215742aa8391071e14dc28985190a2a145c3dc842308e211ee2f4840488e30e441c98bae8847397c55444138ad6142421188dd0a6e144c20944238126227c5d68a4e88270e441ca85370a2a145c52a8e6f14d5024e268856b12aa232c1c8838f072a441c87e8093080a1cd4882848924322a52049c3910ad60e3c87e8f151e2e13444aa85090eba1d443dc8537113a227c89291210fee2394adc8ecf225e517404f8607088e14448a0852d0a4e11ec2978471109e108c04985f708262474535887328c249a49f2447188e2123c4929351152111ee52a8a71084611ec42747b987220e5428985190a2a145c3bb89291cde250a268c56b12aa0cbc284839107261ee42688ecf0fee1ffc44f88ef0a6e144c28c8515132a4d3449288c112b926561c88393126e2a74460c45902ee50e2268c3910ad6) (q (ReplayFast.packedGroup 6 0x112e4768375285900c60188edc888700f475d8f0b04e23a7a186c03d1d6e39e41028ef283df26a477241c98b6a55a202dc68d0c7d016632e85c2806300f446180310aee3ada018c1c91e0613ac221830d0896230cbdf805b1d920a8401e874f00b207bc45a88b3101a20448e28e7306920e0c2d08ec30062069c0d282532eae21040ab82ae8b4300f43ab8737118e1c6c24391e71d7a00c48b341ef8b42618c2e84059918613ac22581c92f7e016c764875700b222d4c2886e5176d01662e981ef118613ac76485a1031e203402c88a88ba713ac22588c303925efc4a941ef89d6112c46181c92f7e016c3ab86eb176d016678184eb08860c3422588c303925efc02d8ec90eae2edc2d0803d0e9e1b942e988b3116e20443f18e730ca207bc7978ec10062069c0d28059064a4c9202dcf03088613ac1868ef70392230c225803d00b613ac764405b80b63adc2cd92af102222ccc3087de8393072472d48c78e6e4c2a0e4c8c308963c0c22184eb061a03b401e8ec91dd63adc77b8e8f1d5215dc0f0823100c20722461c4431ddd112e22189c11ddd0e26bab8858861b3bbc77583f51dde00f475b8ec903c23bac3ac844b13c20c3477288c330d6121c956838891873bbc775844b13c21d643ab82a111861ca477f430d807a3adc76481e10b421d6c18b8759061a1d5c22a85b9048e3a3c33a80610cee1f7c459872910223bfc46392ae93c3112c777803d1d6e3b240f08bb288973bbc01e8eb70aee3b240f085a10c921c8c39e87370ba63bec77f88b511662034408844b24423a64756984b116e1f8c4598811116a2034777803d1d6e15dc76481e10e9e1d5472d80311ce62ed402c81a5034e07b4196932489d727847c984ef09ca13ac22c49e1af6e13ae03e88e709ca13ac8b59259093d27061fa8eea935f1424bfa49678d1259ca221cf0312ce16cc3a084ef09ba498c75f922b08863bac7798ee11df610941f4847d1b5d26a67648eeb1de61664770497d807a3b2475b81df1cb5259e78187410eaa1d5cbdb868b07061ef24a1c11102c924f61ad965492630c3c18082948417067c1054929802e02bca88491dae865872484c0170b1e072a465c017101e05423bbc0132445158e350972688c3005cb729494886f03540c443f3897231221cac32108710e4e42b8982803f10dc0114017802e232c00f439182225f3a1c7c36322f5007e3bb801f0311071629287888127179434940238642071200fc91d12ce0e5401181811252158c29b889d22420e3c00f8391012627bc49e939f1dfa0fca1c8c91d12ce0e5401181811252158c29b889d22420e3c00f80170eaa0e444a1939f26c624221c8c91d12ce0e5401181811252158c29b889d224244941c7801707220e4c4be8931069e4e7c0b98175025e02ec2308aa892fb24744b383950046060449485630a6e227c3fb889d224a007c199801706ae47ec0f9883b1dfa02ec0b88175237250b409382ef140a27840b3897d0592054c0768e62926344941c8839313820d4ca0f8f190a4e26ba494c9310f320e54011892913ed24c600b93d0871f259c1ca8023071e005c4988acd12522aac52185291465259e1ca8a7692630e3c0c0893106a60e540118519123a005c1c88537113a4494890817502e64d4405d81270dba4aec78c8a98923b060400f838f06660e54011801707220e4c22b852d0a4e24744988acd15322aacac284ad13f65c44563491d872a008c2338391002e116c06c80bb0726115c296851303020e3c00f896714e224745358adf1351259e4b389ef07e62b7eab3946095a70d544be4ac985ba465a561c517273d291e1a8984c8aab0d6c2aa49e59fb65dd4872483b86ae454a1c7c01f0666291c3da970f1076005c1c88393071e06042ae8a5b08ae149c87f89e494b71ed486b4a47872a008c52389f7898a27da523c01f002e18c43d7869494871e648d84a2d865657324d2c7ab1dcd25f616e92fa92330d4c78c4853870642ba1f3c3e720dd1ee63da85e50e951e2e1a888528bef0d6c3c5442381b2092a00fc01f002e0e441c784231f3915762f286968847005c1c887b8803f005c2ae8391003e0e4c21184572fb21ddc29680bb0bee25f45168a4712325a14a30491d923a119c4984423802e0e4422d838f084524de18b8a5a88f75fcc83a43ed807a08721f3d08f03c242ba091c3472fe9005e00b83950045005e1f3847b09fa048c00b864923520d4c1a8818115850f9e27e8123002e145c4d2853682471ddc09183e707da17dc51643ed88f60f9c33280170a2e19241c8846312324d749f288fb101205d40b980bb024e553cbfb43e788f60f9c1f684c5126d0f9e00b851708f619241c8839327ca0d4c47d880902ea02ec22c852707da28ca00bc47b1076048c5358a430d1620ec1c8838f080a007c00b8a4708c6022c1f34a4388f620ec0918a6b071e435c2318a47296a1a1c87184252189269623d8649113a44844d2499986622eb2464c34d2351048e23d8123133211ec41d864913de145c27e91a90a6e0bbc44f87f71192059a4ccc47b07260e3c0918a430886111c949809f09ea11ec41d86490eee2662561c66512112af6bd393e4934b1df41a383510cca2692521c47b0d0e1a240918391071e024c87f94b5148526664b389ef27ca024c47a89990fee5fea55bc3452c412aae0498ac89507) (ReplayFast.packedGroup 6 0x2534278896a9d3f06640cd83332f425e1c18d4e9d8c760cecbd04a0f832e0074012819b0292584c0a6499d8a462672278c197003a00940cd835509e2283a748c859157f1fdc4728e6e944b181c7724a0f832e066c50749dd8f3a275a4d1c345068e24fa4cec7b30a791afe0cb819b06be050c38382da88870d1c151ce61274508961128111044a08b608789c6844b061c0c1822503e2271c5058327030608b449c8ebd2b7224fc3fb879d1cfe216421c890e845b0d1474d8509150908960f882250f3a140c11689c51da22772116c3272d4e5c543fb8a21127221644c14225804a005408d8225138a242c115c3212ba20d14959422583e20c9cb5387f710b2089435e8a21130624e2112c5570ad207c436c903083e31ea4754417d8f52515a0bcc6050332065479681f1045627141a08179229a1d5475d89db0a120e6cbfa8607013e0814112897282f308b40f88f2d04562714012801502360d9c4ee875306c626741a08321032e05e40be89c7022257448008fed1f8e1fd41519748845b3cb40f88025002a046c00e8147121604b47578fec84573cb40f88025002a046c3028199003a066c115831b06b2051c485812d06f64152115ceaf1d3d07c60878025002a3cb408d902104a6009400a8f2d0236181439181970332066c0ca844306360cfc748810f064e3a747f99001144a08ac74d8ebd0046132c281885710b2448442487f7106e1dec3be81632ee61bac11685f9040202442bf86bf119a07c2115ca25032e043c8008e9d064e094c1bd822b0fea5a9c505422b86f60cfc89288492aa6244c1b1817d0456268a512c33f157e3a6c1bd8a249d370c9cb894abf89fa142455f87a915b53a461ad8e909cc323bc430976a8887155c2b48e61088508ae1158fd69d230d9c3ce81888c0b005400e802502ba3cb408d8605028e3cbc74d890b025a3a44757c111138d3a6e012801d02ba18140a38197032a3b2c75c8eaf1d360aa41388f0d1e121cbc7874f2f804a181400a8f2d023651044e14605861605740cb801d004a066c3024f2d802a00940cd81952b193cae3e1916e9e43043c4b94f1d8e6a17a2407c713253d181616884f1aefa0b4a188c61d06221e3c26b84e322de0c04302431185fa0c248b784db0c090c364f7919c84ff1c3c760424d8cc61e420e5d36b2aa901d6039807b11bd015e0af816100522924a17401786ae0cc40f9827f002e0c4427384f1302a0a544078f2100ad005e186835703e60cc48a6913700ea005c1ab833104fe01d410d829b03e652dc2c580eb01bf09340e58246802f446c0d6804b002d01d618687fd06ae44dc0f98331043a06ac03a8bc101be58c203ac33103e608741ab830d254a163ca5b914d158e47ec03a883a84ff07cc186833106ae3c7413f981506353c8603b807d048d3c761ab830d009253d408e481390a6593c83744e58ada39e42d78404861b0d5c1988385030e1394189803d052e1d6c18b87590eaa1b44c2c872f061a24dc409821c861b0c4c01e8295020a0a5c3ad83170eaa597c78e830d2d12491c075811d25f6006cb184f1d8d5e1d54a798f1b98b213be25c8c4689cb0c4c01e829709de13943aa87570d9a4ee43dd4f178a4e0f0436a4f15a8b605ca77dc3431055357e1a383431abe3bec63d4f13aa9e116c0938f0b8c92486a41ec58510793c1e740878c9e0b11d409d849e9dff1c3c384856c9df7060c6a98181095e352c77d84c51ab53bee67287931f413bde339962f253d3bce1a387d9a6fa1f640114eeb8a46127c26c853c9dcb0c8c9c94ee187825f8276cc6ff0d863a547604ed383e63b4a76bc1f322ee3b4e123914b12120872768c3212d3a008a761c10530793b0629487889d7b0d1c756c31d0a125c4a754c50d251d3a9e3cb8ea586721dba751c5250a1a1e34740878e9d330c84af94e958cda199c2b64e8f8582529210cc21504320c6a746c76f09ae137c3c6914d05953a268da9218918f0f7c23591d9255515662ac82df04b6156c2a788c69d0f3ff499584469d0b0cecba6979522de18942b64e818b6e45bc2fd81249cff1c049724e7d8b5e4b9a237c58108fe11ba73cc5fb0b7215b273bc5e50e8539d619189829ccb147c7324e738fea238c7374e6d8a125fd4736839a9cdf3b3ca2e8e6d813e39a630394549ccb0d4c892912128c21df405d864928b139861898755060a00f414a86d891af14b420d866708b91246451849111ad005e00b91da9cbf005ca574e5b802e53325e2c0172e092f0600b9514977f005cac74009802e00225dac0172c792ece00b972e975f005cbaf4bad802e5d8256fc0172c652b3600b9644958f005cb214aab802e5252554c0172b81195e00b86569533005c9b94a77802e51e2538c0171d1929ae00b95e481cb005c07240c9802e032206dc01701b528ce00b94c8818f005c0634a05802e536a4fdc0171ced27de00b953a93df005ca4949e1802e4eb24e0c0172981025e00b80968597005c16549a9802e4bb2407c017101d072e00b81ca92a7005c9d548c7802e51fa32cc0170cb1230e00b947a916b005ca1548b3802e508a30fc0170c3d22a600b94209023005c9ce47e7802e4e1a3f1c0171f2d1f7e00b91ec824b005c092456d802e15b2014c01700511d3e29486ff0f11174e3f386c08ba30b7c8cb45c3808e0eba2d0d2bf05aa0752275d14f26a1))) (q (ReplayFast.packedGroup 6 0x5c5453f47d9832a23fc3ec46058f3a093a0c5c3370be5009e0c58a9b004e060c48187a11e82240c190819b032a1814497890706863cd4485836e925f0c840cd8195068a260c79a890b90b21abc3fb95b9020a5bd4a924903920618162848321121623bc3b08605068a53a4b8989cc92170c8443087ff130656e4087890a920706640ca892f1d9e027c8a28902925f1ffc477945d0c0e06640ca911b120726241a2892f12062a96a94889a93131424190836f10b223944c494e9125e4e444814a979e1a08b4a794933924257bc49949bf8336065494840279536062c292855f002a00940cd8195044a1e749e48183004e2a943c68ad5243e047414e8337137e14241908a97272226dc4814ad583161e7429293c903062a6c11289bf064200540128195023a5a7c14d4a97952e12ac53c4aa585fa08943ce8525279226fc1908015004a066c0ca811d2d3e0a72013c18b0f3a009c3ce8225002a00940cd81951e5a047414e873322e92a6e1b98a0f90b21fdc4fed5d1150927b635788591d860a6a3ecc50915964e443ec85f3833606542f949899312226c54b47d9866e266a0c5c18b044a157c0cb801d004a15a40cd87d90e420b7c79682fd05a224fe0c1814891ff0d1c190850911fd249e1a389ec921f044454647d9831608943ec8321124e060c4d1890f29ce24fa487c36f10ae448497a94e9121d27b6190819b032a142479a94c71da1249e0c582250fb20c844f68aa5224e060c49348ff9e6a4db476847d9832e0b7c507418b8642062c4fe8ad5068e1f6447f8acf1536146c74c8ebd00460e6c79a88570af244843be93a90bea1bb43749496941f283c16b47d995aa0d1c7c487d9153d3e2656a83470ad2157c38b8321032e066c0ca85091de63cd476886af0d6e04144e6829d05fa060cbcb4ad595b6294656a83211f1221644c18a509f1323949a58a8c93fb27f45528a01072a215c892948714a3060c49f49fd8642066c0ca83470046215c42c91210fee23944fe937d153e0e6c79a95b91d9e452430386af020a027c4e6829d28aa0cdc52880a9131127f654d92f513f93cee2928f3a9f0b1e847714f418a4a501a79fc36900093cf63d98f22977713ec1918bbb11313cee3d08f2285470a8c17a93ba9e7314648dc4f3786823a6279ad5f106dd3bbeae88a8c9d935184b3193e49d671fd4a324e6f9cca215a72bc0d71e49282e1af81970336050c75949f39d322a124e1c50f304526fe1a28341121d26de4c188590fee2394ae88985068a20acae88a4b1cde2a124cfc5031d35265e1189092928b57bc505471f8a2e1df238cc75303da193ca8446e38c0e50da27bc50d0f5a4a3a1c8cff11f160814805422d822208b20f7d603004505e60f7835507221b8c17e82e302f213da371c4f703de0d5c1aa835b06b2007401286e3127e26fc0a38197128a25ba371c56903de0d6c1aa855f0e3213dc1ab8359003a00940a381970dc61c7c3728933136e25160df812d20751c7e0cb909b209206fc09689068dc724044b586e5025a412227bc39103de0d544a682fd032e066c0ca84f705c60a5c1f3873b217113de17e819b032a1b8c27b8377052d1b8e0ca908106f241ba27bc35513fa15a41ad855f0e3228041ac8197003a00940ca84f703c20decae290b921d2437c371922b028e27b420084a089ef065c84e8379211d0e460f7835907220d5c483890312160d54487871f12010e461c884f68e3f065c0ca81bf033e41a227bc1ef06b60d5427b8a00872307bc1c8835506ae267c27bc359003a00940a3812d06ee40fa1c8c1ef06aa265c1c884f713fa061c26289f289ef00941aa801d06b2051c2b4835b0abe1c6419f84f713b21b94096837720a513de3a982532eae5d6c4c94391932e1fdc0f78355138608943fb839113a65a9c53943918fee1d4c0f7833f128a0e4438f89c6872313dc1c849c393865a9c4f449978a3e07bc19f819711ea200c0ba80bb067e1df41bd897d8c9227924b9c9a111e9252e0f691ca928b07bc1aa835b06b2266c4b9890312ee2614b5395a50fe9181649986b71215090e4ec84c513a507be1218f0307063b74121405b8abe155c2f687550aca065c0ca8eb712fa3c0c930840100b607ba2f9c29712b20a52278c197032a3bbc75b81e11d91090e0cc819b04860cd418d84df0056181c9eb98270be6065c0ca8e571e65090e12185f309e2265c19889732e2a2612278c24309e217ce0cc801d033651a418d44f18702090c27880ef1f620654102908084871814121837d2171090e3028197002a066400e819b032a0c6c1c281511cae015c0c3809f1e66057400a801d05c20b8c480896d128a17cc4a6894b06561d4476781ed069e090a302c19903360e0418d8383032a065c72b81870c0a3cce4b184c512d53cc67868acf13b61ae45424f0d9e1a271c35a89d889e300ac278914c9e4303541234eaf832a4202278c3311d5e0df41c084f1004a005408d8f31033e3c848014f31832a41ba797c197032a3c3e8378f6103be423a278c195032e06040c389d32b8a06540cb83e7002a007404584f1098a2762278c90b0aca155c00e802509e217944e181470c7e04b48284f0d8d6e1af453f4f098a125a343b24ecb8a123aeeb46945c9d73043c80c4eaf92da1424198894b06fa06040c3890112c64d5428c87f50ffe449447791b92292) (q (ReplayFast.packedGroup 6 0x100c8e890c488df13040cb81952b8a42e449c909d2102157c2ab801d004a17b493083d308024314865846f00d216b443291c50a820efc922904b090e49e487449218dfe5262480c35122511e0e3c18ee2898313040c1895b12c51cce0879002898325b43aa84c1129e05e449989211d3a24bc19f835b128e061c4ab896912de258c27c846730991306480873312de147c4b68321068a065c1b88857224a4484a308ec926a21df405d89470dba19244be864f12d21eb43d3896312d603149be84c112be48644a8473392da0c844808345032e0dc442b912513a61ccc3c989c512c642744a691150552521c87486ff12bd274e7998a3512d927161b089d292db25b44a78027031125b64b68199032a27140bc50c986e253e442c5089833206549418178a10f1ccc013508386720bb24e9d1bb0e0255844e9506d8152505ca3250498c220e6a19ec33d2299409e3df967705d5406e2908f3ca02f19249c2500b8cc2548a7f9c6b711193f0e89091250a3e3f0c0b94fd7866e3fea7e9c1272c293f1e89291212cfe3f0e9ca93509f770d8c4df4c598fee23943b28c5928ca37fa7cfc50f0ee53e769c493f90f113e6e34b85fb0d313e5e3d48fd29f1f06ac5e0406f80de01142c985669f17017c04792489f1309849fb4f45926e4cb42c4819525d216cc20085eb0bda56cc5394f4380fa2eea2ebc425260219ec2eb43e18b2a0f82798c74730861d32796c5850b061daa146c28d25793c36009800f0299228e451924122753c1e0af881130293c1628b965c9ddf088476bd037088d3b0e3088eb09d6f2ed49704eaf86ba07cc12381cf0eaa0cec757881102be5b32757c33b0eaa0d740f9981523323b5a751c3c10176049caa74e9f8a521bfc3c983650f193a26190885710b244943fb911502aa059a54bc35d152d2a3616f8a8c921f138c4874e7f8f66157273bc7b31ced086601e82189cb70c74a7449438a06250a5e1c15d2ab526d63cf89b4858f0c1c1634bbb807a4222188c79506212ece343915895bf14ac782424d86ca0932564c35515912b6e02491fe95230b7c54841a98b0206a24ffc30913fd2b563ce8e7e926f1624b624305860a24da567c62725f92b3601e8eb684eb0d0413a4acb864a5d4a0e1c18f03851dc61a48770958b0d74b984ab986925e3254fc2f52db92a6e3a9950895330bc421c402182be008254bd65b15bd2a361ae8acc950b149c54c42a58ea60a9253fd6fd2fad29ce53b8e5a94db0c74a1a4a6786965d6a528c3611765292e01e95a0941f0cb4a8149f785be27da505c5832ae1281601e949a94030b8488e49ff862e28124fdc79b13f527f62948eff0f1927e6294833506b627b24f9c2630d5927b63cc8f07148527a6293967893cf5afc42b49db8f2a54824ecc35b0f3e093a4e9c1972f2d27363cb8ea2925f0cec49749c7816a54c24e2c333043a027cbd086071d6126fe3aa974a936f181c1cd49a39312272a4cdc36506352626075821c930b0c84a7449778a0e5fd249cc1971d5e42740f090de8af7157c2ab857a92673a7c0bc492f8c625e82493c33b178524861ab8e9e921f13a4227849a9207065c0ca95c691ff0f0474447d9851e0b9a399d3b704491b6e3fb85f38642141c0b344ad8a3e44ac9cf42898c9e486a121c6db27c9062e4e280270512090c1448027095a062c55c44ad9e620c8427e8903095a5ef417a9712895b0c845428bbb1e6a24841a38341151a27a42568a0b14d90a26190828909fa17cc54289db094e2a7c49797128be717cc25c89c68be75c5427e8e9b068a0d0449089e9095e1afc5364289804e2ae44e9818bae2a29ca013c02705121ccc4ec818b0fb2065c0cd819511fe17cc48782fd05a61c4c528490f832a23fc48589771402145455289e71e7627e2485c321068210e44f68f34920f0d7c9d747d993b21ccc54b418b93b21ccc54b89d90512062a399c0271272009c14482251e5a0bf419b8733044a06543d9879d11fe1f641a089a30d7e2802399c2250a42065412788ff1e46266a144c90b0e661b740138907044a0b7c00a8025023a261435782890e7a53cc49389cd121d242e013890b152e24e2485c7330dba24cc01385210aae005401285690336065408e86d1053a0bf43c687a1121624e2499c1831346060c1908e990aae00540128569023a1b4449089bf136d1cce399802713b2262449949cd803a00944ee81471dd526261128321002a009408e89850d5e0a2439e8f351e863d1419f914c930b08940cd8195053a0bf4302822505be26243d989cc9267276454b89d9130a0d1c1a287330aae005401285690336065408e86d112660a744858a510f423bb24c2c32106de3cd442c86af0fee56e40828a97137e4bfc736898493b3009c49cc9f3125f0d141a3834112722b6c50589fe920f0c8411282df13fe0d04507836e8e67009c48382250dfe1cdc399892f139b14242908321002a0094791811d137e266c1a38ed11e6a12044c2ca4b0a2a26124cdca670a2a266a4c4c509033206544c48acb14022a941a0899b1dca5fd419b86071f3526261a3892700463a6419b885911ca29e444d8984925f2a1428181111d323b441a08adb0e2627fa485c33712162a944c995ef1309242e56295ef14f1241e483837310ae216489087f71dde4d444fe81831265241e01383690e260baa481cacf13b2) (ReplayFast.packedGroup 6 0xe4e427839294e30d1474c8a7b1cda0e6c3088a4c94d71e743d28a1d2bde2832528c4f5251d288637f9218942f147c50b4a1b8c225172209c6110825285e3a8838d07161354430979a93fb0f0478949fb8a4a1e7429e49f986c222a24fbc33123c927be1098a0481b7036c0bf49ed8b66116a4f1c1f305fe098410f914b009600924f0c7630a0a14046f749d39c3a3924b8a8d12939b096c54a49c583e65a2a4d4d3552b0644c24c9c32f22d122fe31180268d0b1a1445f93e4931b01dc470497b8a1a1dca4b7d3271a1e386435e8e4492db145c28c8b6e92d714dc28b8519171612dc5b749698cc218c434a493386b60cd4287893292c73c3416c448d891a1224826495f86ca454a4adc0b52735255e0c18b5892a7035412545f78f3e17da4a8c79d0389253e29192b4929b043c0888cea84e309c49c149478d3a1c9c8f749458b621cd42f34015802a3aba49cc0151e0d24ce00a89ec925f00544fc4929802a27f2489c0151d6d0c3600a830c9207005473c48cf802a3a52461c0151dfd139600a84e4916b005474048b3802a3a12456c0151db122a600a89cc8ab300542ac4811802a24a2230c01508c11f9e00a96ec8fc7005453947bd802a2f12004c01500111bce00a91ce8d7f00545da4659802a294232bc015175d187e00a8bac8baf0054546457b802a2b1a2b6c015155515a600a8aa88acb005432b455f802a2a122abc01514ed150600a8a7089e3005453540e5802a0392064c0150191036e00a80da898300544fd437f802a27da1bcc01513dd0cf600a89e085970054165422d802a26a2112c01512a5066e00a8658833300544614197802a22d20cac0151165062e00a861e82f300544544125802a2042032c0150fcd016e00a87e2807700544564029802a0492013c0150ad9009600a8028803b08640db40158bae0de40bc803b0982157c0cc8195002a15ec75f87410d160bb488d805b003a0624a44833901ae409a00ec01506f200ec2bd87ad02f21d0400e401580ca00ec00a87ad06f205e40c5801d804e28844a28a1a802b1304278837902f201940c582ed0bae0664112801d032a065c7ae85410aca157c07680ef02a245347fd8ac5067e19d400a8913045a285c74c8a78802b0de40bc803b03160bb40cc85d7003a05447fd87bd002a00940cd81950ece51b2116c67b0cfe436a112c37902f2062c17685650aae0cdc19c80270c7e25ec50b8a210c26244a0c5c5d706f20b7c1124065803a130400a8195032e3d7427885d706f205e4012818b01de05440c4835f229a0cf416f811b045a019219ec37902f200ec84187c483170de40bc803b067a0dfc39e88cf0f4e175c16f84c1032a065c7ae8015004a03b40c5811b0312019435f827100010dfe1bc84c102f20bb40ca81971eba03bc1bf85650aae15a42af898d098a264a1bfc199032a451219ec4c1032a065c7ae837902f20cf40768189098206540cb8f5d003a0de4278817905da03bc33b801501160f4c2eb82a100760664a448f2506fe0ce400088cf0f7e409c3ba87810d12244c1028fad0de63eba19ec03b0f4e175c1bc82df03fe13040ca81971eba13c40bc801d01de0544481835f0679240e1bc81790311175e1bc817909820bac01d85d70f661cdc3a08197002a007401281951eba022c076892f05fa062448188d2925f065401d837902f20bac00a873d05ca00940cd946c8baf00540ca803b06f205e4175873d05ca00940cd85d705fa51b2489c4c1032e065486c907903c2425a2ebc37902f20bac489892f0bad244e260803b06f205e41758741122613c439b82e502ba52648a6833903061f02489c03b06f213040bc82eb0e82065c0ca8f5d12265c842eb837902f224be84381889227007400a808b00760de40bc82eb0e6e15942af80250cea1e740c480ed087a240e47f814c8baf0de40bc89e3007613041758741032e00740128195028e244c0969033207607848214379832e13040ca83e700760de439d85d7002a0074797906f211e42dc0458403080261141e990a92156394c03492412489175e0cb84c1032a0f9c01d873506f313047978197032a0f9c2af85570bda100c1e9803b0bd21a2c346906f216242b485985d7215105e601d84c10abe05e419983792f423afc27848cf8982065c0ca907d2132078486e437980760de449945418982065c0ca8491a19a41d40f09092850f143cb80406b81d6091a032c4c1032e06547f88fff03c2402201dc03b2112240c260403b8982157c2ab81970332065401d8065217201ac17682eb050e3c0478189392b8a482c13e85ed08020af4250406ba17200ec00a802500d60482032d0b9092201941754491a1721504032c8cf007613040cb801d004a065415080650e46052484e893921725714825873f0e724a5c20090e721d20f4c86585ab0d3a1242032c8cf003a00940a484c10abe155c0cb8195213a24e4ae2904b0bda17a4200926100ca240c33b90cb218a435c9448fb0919f42e40ae803b0332233c7819274919f00ec00a80250a820b7c08d454180760b94035c28f04d21c8c2608197003a0654840909d12725714c2190e70afe4a5c201840121d20f4c86290cb08fa01aa237c15502b23d4a01dc4c1032e005400e81952022420449c90b92b8a00ec23787230e7e1ce487390e904e212042bf869d0d82233c8c7808b07a6)))) (q (q (ReplayFast.packedGroup 6 0xd9c3ae884b0e46261c2848a630cc2035cb17484f800e212c509892b068a213c55a8ed514e9213e003892b1096284c427851d15265034528c9b3232a21643fb95b9000e044453a484f800e212c509850907160e343a8884f14e5212e2848751000e0e341c58a79156a27645498181125614744258803000e2764549879f2a0a2942242c387071a04642424a79800e12fc53a4a77830224aa537c3c1082a564a535d29f1365261e296898694d3215c532d1211475298e0038aad14262aec530c6111dc9294e47a8a3a94a3521c4fa4413871a0e2c3a98412948b14ac0cb817e94833984bb44a3d8bca1d2c32b91b684230844a3b4a3b87821df43bd86490dba29da45ac781116928ae25c84c51501289e25c84af151e27645374a1d8972283250bc4af097229ba503d765080a0e942ab49cd8d261d9c34b49a78e26269caa149b98cb609fa4d3c44f0949261e3c687910cc21f12005c4670015260632d874e92f3192406c8fa4855f2a6415749418a5a24ca49ac0712fa2128a48dc2df139924160df82b08f0f1e5c6724007800e1e1c0c38a07097a283242ac1551e9910be0aa95b8800f10bc3c38a31000e1c8c482442f898e001a216ce651ce50e4e7378ab682fb0d1473640078f0e001c4828a80800f001c4fd817c800f001c1c9417d885e060c0038787072605f442a43938f0e142c2168a2a82fb0e4c3c3817d0a4214f43d4891a82fb001c3c38935072605f455084b114810e4e28f8509072524ee34a86c3033524d651584b114a5245e20a850b0c5e1eb4b7596d90ed60134896487f8a1a267242ac87f124510b625e8a4c800f001c2168787147612f453d442d90aa245ca0787750f0e2414216491790aa1e1c3d085250cc245d478f853d295216f4a05490d8a0e3a6a1c9c32307160e343a9839290ab060c2178753068e2154491851f071a0e2c283884f10161fd40aa85f2920b12f425f8a3c90ab1e1c43f851f10a921fe25e891690ab0c8427f8753071a0e2c42787f52b9910be5478787097a2912216c787151e2a043d091bb13d60d042168a8726fe20ac4c3442d8642141c21096b307363cd428a97f513921abc4c3809f085229fc53144138a3e213a032c3af075a003cbe8400b870e0e2c42a4007801605b4210800680171e1c032800b0a0e1e1c20981831276250448b83471d3624349db84c71269002e005878700cb11940c1891680170c8428383870716104c00582fd067e0d9c49d850d0f2e45bc21683708017104c28383870716002c4548065067621fc442842f0152060c482487f864221843ff9465087225e2209c3870716104a032c06503062414426d4bb28c9002e0c1893a800f21fc0058006885b2164303842c80171e1c005884d1237290425e8a86909b147c3c38a35148a12f4547400b801628d4535400b80161d4c53c400b8a0e0c841c6838b0725001e1a2887f0016001c001838d07162994190891b130228d45348753109a213c42588fb10be1fd4401939f156e05a40ba92990155260628f8a3514d1246e2818a4c92230d94454487f8f0e21fc284891b0c22244450b8a68922324441a2891b0c220c8c8ca888d10b21fdc0b38481149924461a2939112361844488491b868a3b92488c9a72742260243fc3870716245c48d846508251e1e43f87871222060c4a083471439244643f8787030628d449d89b9126a2b544888341143b3a6449148558646141442a4a11aa524522501c25b2ab12156308885527a926e6af78922922b0f04bf094c52a9e11cc23a868b2f32155c1d480c890ff061c3c3818312291e9620e8405081a011c0cb47878f0e1e9443f850d146a289c3d8928e90ff1e1c51a8a790f4b1e1c43f87a90f621e9450e8a95096628423d2c87f0f0e1ea43d28a95135a29847798a52935b399442b802290ff3aa43c3442d90fe10b23d2c7870a1a4a3c3c387b1152a1e9428f8753071a0e2c50880230a0e500a3d2c51f06a61d4c097850710151e1e3c389b90f4a2aa45018aa714de4bfc3fb885919ca26b40c391951421280e3a8838d0716147409784ab151e1424259884f10162a043fa834b15aa2aaa4dcc78715521d441c6838b0a3e26e40978a6f0a02213c3fa92fe9373147c1a987a515521d44528880a8f0f1e9455487510a4214f426c84f507825f84093878706a6147c40547878f4a1e1c290853d0782237c05d84d92fc2049c90c8aa9151e26e497f87070fea280c892834b02dd1e1e290853d0782237c26c921909b65654333878701da24a4a958587081926e63d285210a7a0f0446f80bb09b25f840938aa925fe1fd4892816f069e12fc4dc8ce515ad2aae97f89ea90170e341c584d5101605ca554c7a515522a84290853d09b2136c2858a8714ca04440c38a23068a17cc3fa9121097e2b44aca92191442192436e8add13bf147c3bf47a593be1e945508aa989562a1a3d2c9df0f4a2b7454ac51f151b0d4c4fec9fd150b02ec0ba926f10121b7447d95bb078229de93d95948f4b277c3d28a2314d70d1474c8a8693bf29ac4ef851f150a1edc53b4a8594d6277c28f8a2714f30d1474c8a8e94ef2b5caf78a8e93bf29ac4ef4a7390ae39d2538c3451e29277e3a8838d07161424197884f10961fd442b88e3100656e4ae693550ec246e435789df130628324efc10502aa59fc4ef8a5d140529ae3d08a7114d5) (q (ReplayFast.packedGroup 6 0x105422b9213119d294619d86c914a143fe25c8b68a1fb10342038587076943a60fb822293371d5c0f9899a92470f04aca952b12461032745c5191d15269e29489a6a1cf28cc04b50dd828a04f401250899f26418a843d4d90439099e133855b24c9280e16f8a02a107136495c506384b60b6a313c6390c4e009a826c25b0e2a397a397c72f0e6e0a62813c141032e1f7c04e50218bba178c0134faf898612e46e340db86c6036a7d6d05502ae3dd27c5d06302ae3e0a7a9c4730d593d3623992189e6718c48a54f2f898a12e47134f1f84c226fa78ac2250fc6177cbea4f1383e6087255cc6e515710aae0df82aa9e0f198c9604d07a85a341a124c2bb178a066c1244f0186f239ea090c01b001e048277fc15320413b662628b749d6f4dacb168e2c9d5f043ca9e4e9da9765742746ce99187d271607f82468dfb1e9c19d8631138a06ea2b2c4150d461592188c6630622501426b8e7b0dfa1bdc74681952ddd3a5e330952522ea3b3418882fd0dee0b2c0ca97929d2b5e541654e8d8596607a742c4b91bc9081e411831d068607b410397569d031e4cbca88b32e9a15b437e981e93eb1e4c4fa4e798dee15b2353c1012bb511e6353810108f139ce31b8625004d2756abd88f68a8314b42a0878d308618e436689d49cdf154c96e4a9b8c9e07b454d88e29cdb39bc35b8e6c9cdf33e435a8d0695430d1c5504aa786862a9a458c89b242a22c2736c6bd1c21224e3d194048fa31f4444948518fee447a3e7c7cf10a1398674c8e12855f0d14096816f100a44944218857055d394e2bc8d4d8d82233443e4bc58eb246625dac347068a2de22a4c54924ad2ebe1bc8eec8007000c7c541c38006070a3eac0030fa91f1e00187c690a3000c42848938006224a2a6c0030a9921f6001887c914f000c45347d180061f423e5c0030f952eb61a2834316152b765ba95ef16c92b5ea2a939723192b46199838a958f043c0888cf8958b1b14366855695830d2c0968abb822260b255ac50b13f52ab6af78d8495570d843d0952495531e746724aa7868231da550c34319792a661a4913095270d0c74d4a8f989e14546fa4a878652615a540d2ff1c1d29ee3da899093d71e6c4f54a7984b64d1a4d9c2dd136529de63696b3197129d69aa8cd294e712e470a4a6b89722d9252cc1270dba2b4c6364a4d8972383a521c12d1a9928c656997e9159128ae44d91332c41278e11289e2944f0cec4544a238c3241b250ec52d0a81285e3c997950a831e3437b854092b3256414b429f868e0a7a0a6c85914a903fe07f814c94270bb416b414d80f20532506c2e3002d28262f288e093eb3b3445949eba2ea198437b8ecd044a1f8c2ef868e80bf017c05e89bb8fee23944dd49c990ae0dba4ddc003065e1424adc816927aa03d401a92e2854f0d4c3a9912522420a9c42449b3866226ae12d88d5a68e104a2e9c7b50f72179434c922d0d2e16dc112454b87a2152600d84788a8f0c04b87454594124dc226ac2fd2665104e40188f526a259fc36e812715a50e2e3da970e870f0c8c46a4003800628ac1c3400b813e5fd2003c3411d35000e1c5800308262a3a001c00709aa0e1c00189b30dfe275ca4c87930f3615142098a0d14f6465400589ab2ce229322a2c4d514460c8433991c91375150e3fa889d11c63b3caa88536800721643fb800709aa26cc4eb879313920cbc00195cd1419000e1c384fd000e26cc4eb8793139221643fb8ecf11ca44bc3cd87230a96152400185450a86151c2098a7b26aa002c44d85d293ab06b4a4049c988262a1a4d9ca17070d263e1b08713130d001e26a800692571c4c56949238b0e233a003c007031122d619d8e97075a5bf42c8876c89ab0e2c1c38a2714550e2e1c38a2b070e13f425c84d50ffe4d5445a838b06a60d344918a17139227ac0a1838d8e0e2b4a1c5c387098612e45188387142e0e1c1c6838b2852145c52948b5870e28741c3838d071650a442c8022910b199c494484b8bc21a62405c629305d13561c384fd071a0e2c3a9851709a9138638093c909c2202c0a792170cb619540ca96ef004d202e131935a8fd31d549888ee706721b2c26c84d70c52187474682cb060e1ab43c4865b0329121638186f9004d104e25c8387800e29d42098a13070e2b0421ac3471d31104e0038a75000e140c1c38ac10ea6104c3fa84bf156a0604495851f06a64bfc4058abb025a5dec4fa4413800e0e1c560841314ed0e1e0038a75070e12ac5494387800e10d44258abb0f32284c1c38a6b068612123edc47329a912160038e9914e910d61c38529000e1e34760830705fa0d6c1b28a13136610d4003884b15761dbc26c850f0d5a29643b6800710962aec303906d131e18dc4674435800e29d41c391bb13ea3b044258abb0d5e5ddc2b489d4870f001c38989f50dfe2ad4384870f10962aec1c3838b14ea140c52191f10cce230c24289d5067256fc0bc88b5131e1db4287832b0c0e296405484350fd22212242c503064e094c35c81190fb61212531c2532f79290e003852910962aec5218a1314ea1c4c79b89f494c319541884a518c6e1dca427c7130499212e003884b1426213c5308a592ce22942530c84f000e29844d994d10a2a263a530c84f000e212c50985090686298c55a954914c22ab2531c0071096284c1a18a6309662a4a531c007109e) (ReplayFast.packedGroup 6 0x19241c384c325da30bc28a8db4870f0d0c9c8838709864bb4614465d868613148e4885911ca19749848e028d070c841a184c51902035c34189d706de21643fb84c325da36e4a328c328d07381c77d8c628cbb17349ea92dc81bb360400f853309fa1a0c32e8323114a13347288faf01ba476a728c7bf21ad229627e8e510a2e14dc4528861238d39467288f158972388a728c343286e1844963490b8c2250da32ec6830b23007c6c084fd264a5c221d7c4c51ca10ea606b95b30752116ca8e83cb0b210ea6ad9865d0752155c78a82250bbe0ebc06e86988d07007c27e8d8101ae3c941b39303204e1a0c262930113ae2484324940f12160e1c26184b925da36ba485c3430b2f19b4333940f1d3612e46a08cfd2b664adc0d5890b286e233c3a086072962165a980c53319021f148de86490972387c1c38dea8d07035c1b39303204e48a4a0789210c92199c33683431d361a0c975ce991c411a0e190834306e23f2442e810502221f5c6808683066e4adc0d5829d0c0e51f2914c4b9098a38926c0cd813019456e61385151b0536068ad80d7003e3604b94835123521924a8e98108b23164478a515ba79a035c8ad89d6a33312e46bb515ba81e4bb4c084c819dc6198406e915a803f4c0491491992632007c06b8f251902329c41592eb1dde2fda98cd30124524664667801f8a2e13f400f4ccf898a333a980d22923324c0406b834309fa0c8474d93190f4e13349738e991a054c6627e9319264b145c00fc01f0a6d4c661a192eb9d32130c9758dc6a60348a48cc834309fa0c8426284cd1d32389a914d22926024662988c34110554c0606b8f25223e131463e8f37195d48a68cc911f24524c0408884c51bd63bec622522981ae0d9cb73911f2606409c91495d6a6030d0c7e45229811248a28ccd80d23324c4498c9301264a1e9c08f902d264f04440878cdaa64b035c79282e721ea130c26280dd1ae14c6606b919926224f3498087a725cd4c0627e93012632519400887f71b4e227cbd45199a622035c7929325264e4664777c7a71ddd466627e9198a64f0b9c8565325a6224f34a9f979f23314c666c18a471af94c4688f93cca6170cdc42851c78686471a984c82b18b94c0e1b380b1015a03ac52253019846291c6135199897246645238d8ea5fb0ce4367876ca5e30c7c8e452ed878247aa975c6010e0623fa973cee72b6628fc31492e38aae4b6206ec3c101ae0374acf918ea5bb131461d52cd898636ba963c4b91bdd4b06630861118cd4ae6be392b7ab661b340135181a2e6460432e845aa56b48144814bfb864e2fea53fc5e514fe54d2959c7370941098e0f98262a55f5e74b18485191ca2142483c90702864fc479252ab8c925472498c045008624c4abc52a9865e615a0b8c0bb024e05c294cd2ef256e0b042505223808e0ed2428d37510a1464638392228c030f047fa8600a1d3009c73990e8a273464489c821e8c030f04293951d242a46d430049298caa24a294bc1d7271216d43484305844a0c12948c6970d2a116c2c183c1079617b215cc70d0e2a0ae2944c5fb0b5e1a1c33a52838b160a72940c305066652741c2492986b624a293cc4c5097237aa442c35b110949d68dc8c7ca4e30bcc3b64263839e098c465831aa4df14a43c084a4a4db46e469842678026099a4f1c07322fd098e13181d113c5473e502821c85730ae48e749558eae2552934c4b91a85409e469813b148a10748135261898a12e45e652498b065ae291cc4d72471491618781030fbd49062949542a45b10342038587239948a61e08527081a54acacb92708be3154c2f852238e261eea910c5272a861c4c7a688cea3f711cc8fd407f879201fa4d3c527242a116c22c91b5094a269c38a8600a43f088c8ea863ca42b0f0446f4f89827a3e228f5c52708b6116493d841b23d547ee38689f2a3d716dc8f551f1894211cc8f851efad92088a0f0d09d21be078484046ab8eb2189c18243b789b2135c1db44ed89da1aaa8f6c0472625078e87b8f7503c6428282ad8471ee93bfe77f9054a3d307cc199937922c138ce2a78e32a3cf12e46e051e386ae07cc199916123aa0fe431e40fb82be03ea8f0d33b0441476e29385e507821a5c34c97650cba08928ebd843081918063008674a1071364841936109354756111858f0439474e5e28626a3a348dc33a862721d1329627d84f919491aae23986ab239f54340134a87995a25b46588c9d150e31aa8e5c2532da53dde1fd83ef1eed0ea632e85571e2a0ea42c8427f8cda09fa8d2cd8f2bde36aa8cec467148d466625c8d88953b1b2cb1a8a9ca31f1014023840ca2f71a5c34a91798bb208928b4c25b0e0e0d7416f963725f528ce29486250c6e28cc46191a4a2cf1364a4251638d9a177c3a6515da44a46fa8acc1ad119d45367398ee694ff4b3406e45bd8b7a16c42064591875a164453f5145878253128a0c4c51c1144ee1a38341166d44de33688cf0c4e52aa899c1ad0d9a178ca7047bd8a1e1ef2898c5290f264f22427c529109d44b63cd89d6a25335a4b538cd89f7707cc7dd511f8f26275a777c6312f2a281e0dd86c30fc6155c2ec8690922b149c1e085e5140e29ba05bc0b71ddd03761e08527122a065c06e97c8a23b449489094612a3e4f9288ac4b916992b3e31380b708aa111c56783ab004d442e0af9624a20b))) (q (ReplayFast.packedGroup 6 0x49d27c5c89d22424494b3f812727ca19247e1869708023e2a7e1c35307064bbc7e14e8b89f2146429b889d224a0d3c74593979d4605ca9c2d38525694e561718850a71b0b8c4c88307268d4e1e1aa82e12e1e0bfc9995385803e575c4ec8a5b09f24e147d7526d8a32130c9365385948e479a9c1cb8d164a5c5c5c353738c5a52aa9b6c33305d25782994c4c509862d52966d2ef1fa543465c68a1b170d265e86889971fb146762dd94ee94ff184430a8afe876f007c1db8a7f0f5e4674966846326524cee3d783350d963b9ca9f899105c60c1cb065329929a4c2608f9010a59b007c53f87af21ad1b0e3618026a33b0edcaeb4a7f876e29fc27c91e71f5e467495ac4c30972324a8f3c4c323cd48de2318467098a37624b5c1251ce6088c11081f70fbe06bc013490facae5f821dbc96b231e243c00f896b0f560f0453f83b70c02047c95a92cd08ce48dc28b8a3b11ea12e43fb942d19f94b3681680ed02b23e0a95acf1508ce435a4b5ca7f12d6243c29a8f2f151b2a34a45496b878229fc27c890f12d63cbca45889d1fa744848928527283e59fc7e99350a533145c29b889d224a149ca0f91a72cfe3f4e2748fd2a46f0d441a98b0e962313145884b1599962c545fb85190a89329e25c8cac94ff007c4ec95d7003e026e3cc892f242a221406680d30a521e648d889d930360d6c53f809b125e137c19a855501da03ac174875525fa28145df827d2f6529fe3cc95bf05d21552487c181003d107625c84c5195e31140088e1e829b130cbb8401f8a660624487814d246e329c74c801f083a29fc9665237803e14cc6408188803f007c91d4d818f4e3602133c00f04cd00762c7801c9d1313f474448138706204a0a6c4210299483691b92b4a3974a64aa649298f4624a2442c88527a1455e19391ca9d2b1e4c74a4a178a5a285a89dc7b32be927de1aa89f692d31e544b44f33868a44ea74bc33b1e651bf6a9f86fc93031e5474b43118f260c4249ac3ff12691fa63c987e8907b1e6c4c044e18f2a1382405c7af10151cc6398883c9e87510c7a1455986ba1562392c5af0e493cd61908f3489cb17ec272430b86a2455a02bc30b00ad1b263c986c8a25702ec062943a9ddf0cec3188772883b10740a68d31898a130c6db401f803e053420e890f01ae3c946988c7386860d046394d31960e11a45f4ce991bd12c1e74c8dae8cbf13145b0441d883a48ea2c8c343068a2c1a1d4ce991bdd053600f933b0cbe05341d4859117d2118c25c9115204237125f4d40f1f5d1646487814d2676007c32f83a9281e4d6c27c84630f4e483499443a988c6119c8f3414d8cbe4cec00f890f22565524777814d068e118c27c83a90b222fa49ec8c988b2312e46e2859118550ea61d49328829b118c6f180d71e4a05346984eefaa9213e423187a71dde48349848347265312e474d8ceaa613118c64d8efb186944ae32f801f08ce118c994890e8cbf4cec00f890f26da197c9ad9373231e44ac28c89fd09724c24714512ba6b64de428b912b14754de625c8b6ea31f0f042f28405231e0ed42c687a70d314dce9ad84670c0202ec87f851902ea12e440488fb1476388a9b6ca7f26ce1bfc06b88fea6cf035c300d51d0c0216dc47f536186860d14588535b86860d1c1a28b14a67714cc99d8188a6af12e470f533b883a575a995ce991b8d4ca664b834326333a646e04d5f8682357a20ec3c10a4e035c22c954f083a065c0448407009a03c20a6ca3902994c0e3ca8a6126054c2627c83231d12260a981c3391c1205e426c876d0c52065446194d4994f0d0c1a38ca6a60328e442c50219472328e47a880326a24f94b3f94610dba192409380bb0421243e4878ca30986359a651c01f121e118cc07490f8a66243c0c4465f8a4e0f04bb286ff1442197c93d88ff08ea565403986672042463c0668024921f4f3400f8a7f121e328c4eb4a7f87821794a9a8a7f080a488c2c68698a5cf57bc6bb4ff586a63fd296ec10f30594836ad98ee7147e18a40ca84db0aae57a28e3c0bb25cd3fd61e08527224a44840ba81730176049ca8e91b50c9255d42524e5186a20d4c58147a58a560f042f284590f4a59a2704c33902f21dba6c0c6cb2b663b9c3a1870303290ede7738a3f076e4834a544ca5824e02ec4d3490fa33214ac23184671ade035c1e086012a3a11642db890e9947035c9764ca1ae8246e2456c5e52ec51b2636488ac993b1844bb44617a25e1a74767945d014e028c30586170fa131f6ae88b1a97e3519461349a787823fd44d34be781ea000a452c4b916b51a0e25c8b088b230d0c9ec44cd89722db21c3c33705d62142177c51909f214dc44f87f7113a44944a195cd014e0bbc74581730252000a00fc01f247503763c095bf1185007e6c080d71e4a037400f8ca5070e133425c8c750972295442f88830a6e145c65944cda64a33421c3c0d71e4a32041c384cd0b220d04639851517cd16462c88beb145632822c8c51520922fc2266c0d7070e32041b38f252606409c26689d7124216441a084b918e916462668ca50b22165e25c8c9c8b2341242cb44cd899a0d042628c7c899b1314663890b19450e1e7928c7f06823a6465840dd9b0203741c38591064613ec26684b918923bec6f7465d98ca145470445918b220e1e06e80d71b02007c27e832119021a0c32e89d71242) (q (ReplayFast.packedGroup 6 0x44fca5b812501a2037a04dc4f912ea4d54546812d11ba119c91b809b1c992a366b18cd70f3203724bac5190fea1fdc892889f23724dc46ad43af803e4e841d7480f901e25c606c8014901f203c1d742ef8a320d5c27c8229151a227444f912522425c6c3fb91b92cfe4d440f9935528ca049c36e897115a6304c4ba846705de30324b8cc0312e2119c1778bfe951b146427c8537151a48da108c21129152bb69aa946515d92c0631895c88423007c66782112fb60364332951c8423007c657835716024494890971b28c259fc76493510176049c11f86dd04212c063fa9465098613145468c30932700540758e968cbb2fe432e801f13b21d7428a8c611a622c0457d851708ce29fc4c94d3198c227643ae8a0d1a62145c9c1844b164934c6630832f0972615c5b44c61865e14544ec83570a32615c6988c610a865c6cb1f830f18263a2e17093328a870cbc27c85429a630cbc28c985709722764b5e8e229a5f4d54a328c0699df04b41a592dc97f319745fc801e99a33c2c2ae4bf98a2a32bc5fc8cc789722bd25fcc5150f6a123c4ec84f90a322fe429b8a39100646e46638ca3182d331e1ab838b18bb0c04a084bf9913a227c89287f723724d54603938717f1197600f8cc70cba13149d0851518ba146457e465d998e007c2628cd10cba145c62ec515065e615c62e4cd18eba03648f1809f1d6218445c196bd1c99333e2948892999703643329290998f13146634cc985ba005a663c01f195e0364332951d0a2a130c6184caf86ae329e0f99410849307cc789981523aa00f41244ca586924fb2650d10b004931fe30c8e4e901714a41ad878d0e1e1c248d88929032a202c497c5850d310376294835b0f1a1c3c384892f09be46c406e8e7303ee4a0254eca3f09ae136417195b30d960cd48a689910e060c1c3a28a9d0b66129263dc5190972351c6508d0297eb1b1c5f9c5570d292c46a3280a92c012c3e19686190ea2519405487f50ff6568c42488252681299608781273059165e1aa87070b2d25b624898048b2f0b84b74838a89df30ccb438d2e876f29943fa41718e0e0eda00fc1710b2e13bc00f817112da2bae4ec92c692db05c493c44ef89fa007c0c08171114a13bc0b8896d14a712e46f4496d9586291c47d8469101231fcbb844ef803e57640b892c712da13bc0b884c3097237b48c78dae92db007c0b88181151a34c2277c01f02e249e43da875d030213bc2618b4b194a2fda277cca30fee239426187b528ba13bc30395b305c61a548b1855689df5174a168607236e33a21dbc2e10f7105c6277817108ce118c1db801f12da294c64b8cc9078222840c088e3161e3f4c5f94a53876e13bc4b6817108ce007c5298aeb1c9e276463d4aeb8302119c23188a111c6449467789d91bba31fc5c34a5394a625b627781ff02e2118c1db801f15d625b4aec8c9b199e1ed45fb496d95d6007c27781ff02e2118c1db818112da1ed45fb8c9926ba2fd24b6c18103fe2c4465188e5098a25b2575c01f09de07fc0b88463076e2bacaec8ca70f6a2fdc28a8de2994f14546574c7f8a320d3c9cb817495d7007c27781ff02e2118c1db835103022bac3da8bf517ee2d5c7788ca297ef0f042f291b71f36574a5fac5171142238c4729121194628ec88a4aeb83020d4463f85171142238c4729121194628ec99444ef82e2119c2778aeb194d2fce66589d9098a331a575c4ef02e2118c00f8aeb2bb22fdc64d8ccf0f6a476a575c01f09de05c423183b703022fcc3da8aeb19a22fd48ed8c9895d72bac8ed8b0499a3007c1db817109de2fcc0c0835319a12fce0c08b112042131466644ef82e2119c23183b7003e13bc74589d917e6377472781810c022e1c05d8519069e05d451c880297e713bc529c17108ce0edc00f8bf303020d4428b846708c640845298b529d1713bc67781709bbf57bc5b44cef88ce13149ab4c7b898a392a277c17108c60edc00f8c7b13b21ed40c084ef19de378c8ed8c6699df27641f987b513b2118c56891db16b228e4401926c89df007c1db817108c631ec0c08ddf09de1ed456891db1a5e2d5c0968ca324361fdc324942d22f656cc6774ddf86a2007c1db817118f6334628b801f02e2118c8108ca514a62bc2652c7b523b6445263dc46318f63294657d5d9075d32960c08c7f951a13146ef4a8d8a2e2a3263dcc7b2bb23cba63dc18106a2145c810932914a728e45294bf38972388258ac4c509723112543c881086525b666688a117e505c64b68171003e06043414a5b89721314657496d803e2a1c4ec817114b64e141db818109f22c5429b84b912d92c5644e889f22422394868851706a228ea543c17124ea007a0b8c1711d1613e428c8537113e239444e912514b60edc54391b918f6286c63f4a87803e27640b683b706aa0b8425c8b15150e05b46524b1586aa05b417f833326662c52652c25b266633444288b1482e33a2c27c85190a6e22748928a5b270a3f0c27c8ca50e2646ec1e092ed02e21282652c4f90a3214dc44e9125199e5184652967e9f170f047e94e8b9d164e1252dc01f14b6007c1db93851f1649d60c0948a9f1713e428c8537113a227c89088e51d163e2c4ec87b5236e1574303864927ca51746684f8b9d163e2caec8cce9f173a2c27c85190a6e227489091252cfe4d4409386dd09423e2c7e1c519098a) (ReplayFast.packedGroup 6 0x118a52cc51709f229342339371148e227444f8b0b224a1fdc8d3967f26aa29625c5d3e504a25a522a1c4f9171604b48dc88dd224a119c2a18e348dfb1bf45ba4b8b9a9e4aa46a54b4f9c6a14546264b3394362dda575d35516392a1e069808701e110be00f842f151e151cba14463a8ca6002217c4af003e2a3c231842e8dd31ba4376c6ed1a99118e0c084b91b0910bebf8842f08c629a62578a728ef712bc6cc4463895e1dec53587a709f229a425c85371a7a118c0968cd11b7929a644e889f224a1fdcaa9935528ca334ca9f8c0e8ef714cc0c485d3866a0e2a217d7f1085e174c25797f11aa238f45438b788ba712bc6cc8ad114d110be257877b085e2cfc6cb8d1d2b4a150a217c4f90f6a130c21785370ba62ddc5968b0b169e150c1a490170ab9174e3da8aeb0fee28e42e9946518a12bae47a880327ca46e4324855d1a51174e27c87f714724d546848dcf05c6174a217c89f0fee4d54a328aeb113e1fdc44e9125237259fc2178d4e95d72bdc1998b77272a2c723bdc4f90a662bac29b818906aa1ed41c582e115a2264417f8b3311ea2e2c36e93510ef60d445854b8b8e960b5416985d929dd2cce3fb8a3902e12bae44e889f0fee4d54a328aeb1b2e307c66e8afd85be4c2a575c7b515a24e1c57b4a8f803e4daa543d1b9224a150a534ce3d0a2a314a529c4c5095e2a3c71c49a1a34a36b2427c4c53005197e3fb8d071b2a38e416e930a8753215cb10414d868e0d0469d409ba376213c3e2401f803e294c06a8f250cbe2bac4d0809b029a29a474f83a894d303547928b8b14d22a1c1a0940d1a752a1e27e940d1c164e4461e4a69a81a38120a6c65f0642294c00f836301aa026c28b8347150e12e461b814d14d2588232fc65f01364662575c01f13423c1c04d865f14a603547928aeb1b060ea669d834107512bae27e919906420d1c28b836301aa5974bfa8649013e509c0788a4501120532049c60701252a1e8bb86492cb9297e06c866508b64b547a1824a94a7197c91d48a58f5628fa32fc18101362684575809b114a007c04d89a101b2197c5298a5f08d22a1c32493ea950f486c093812d2cd2349252fca5306a613f494c91a90c924a1c1254a53aef60b8438396bf11c612e426188ff1bda5af444d8c288cbf197c04d8a529343026c93c45478f6a0d5ca08854709dd197e00f84ef0cbe1ed400f977b15a2268232fc09b0cbe007c66791408cbf007c66581810f5e007c04d8b3309fa0d5c32f8bf715fa2a1c1348bf914be381c9a28d3894bf13141968a5f1a6e28b4b1f812d11c64874a2e97fd0dde1bac2bc860d1a992fe661d934518152a1e27e8a8697ef1314b5e8e0696671ebc599833104b60b742628e0711aa2d82599c65f09fa2a1c57ec7f719452a1e262935519ed0ebe07383ae876f18546d2409b876e026c00f80d51ded0ede04d801f01aa3c9457e83b717162a1c2338d5f105612e46214a87803e026c1db8b8b01aa3c9459984f92649099eafc813b02820494792815d04cd0ede57e809b003e060406a8f2517162a1c23184671a42369c6118d6f069a145c1db9464950f007c04d8afd1716060427c8bf71b4e309c5f886150a8a02a454387fa97ef007c04d8b8b09f2145c29b889f0fee519427c818101aa3c9428b8537113e1fdc60488c90c920bbc2618c1897170d8c06a8f252bf205040f9963084cf26fc133902696672c5c9888b238972351a58bcc171e6e3122580c34710552bf604d801f01aa3c942774afb95f618645c24aed87065afa519c35d23c92686293866527721a5c34a841b0bbe19124bac0d927d5203e1a38b8a84c700f4131409b813648ea32ec3211d12260a04bc3650a524ffc3c687090cde1d540f9833b012e39ccb9544df8ce60bba04bc33b06ca07cca7a865d09be00acc0a86070162446c3b98097035a1b1c2b6465d86ca07cc51992a5223602c40d690e685df0364a8e4171a6aa5194602409b8136276432e801f02e20bbc9bc82ef0dfb145c1ab84f90dfa1eacbbd899112ea227c40787f715d925d69b890fe901f13e444f87f726aa2c845fc8b168dfb2e144ba9371141a227c4d08b2285df2764177851906ae13e437e87ab2ef6264463d46fd89f2393c2a2937118ce227c50687f726aa345a177c35705de1eacbbd89910dfa449489094612cfe4f949a88ec90176049c32486dd250e4aea37ec51909f21fd444e935526e212e467e42ef8a320d5c17791252e3646e418781f31d16203a177c51909f21fd444e935528ca4dc468a8a0d18bd05c604d865d003e05c457e84cc82e3026c32e801f05de146424789d909f205c437e977b1a5e1fd425c91252372351a0b8c51913b2345ca1687f5224a46e46b284c302e2378a177c09b003e19741778afdaef613be06c83af8cca4faa177c7b505de0c040f9838b09862fdc27742ef86ae5042108c3352d260d5c0f981bb0c622c04b45409b8cba007c108809b075e0bbc262968117150ebe28b83af15fa131427c8b8316662fe623388c90c924d8a1d7c517075e2bf62628afc971319242114afd9706151457e4975970a151457f43af92e20bbe2628b888137084432e801f05de026c1d784c512ea519458a480f982a15146ae43af8a320ebcc0d84c518ca151472643af8a32131463185451c95026e00f880f075e131404d4a8da9ea572430386370056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2eb62838ed0969f44041f88f8096670bb451982ea963b07cc1ae8f1e95d742a485684271f512ace2c4829c954f4784187928295331e7437f8eea952f23bc4308e7495271e74a094a8f8dfe2542449c51b053d20064008a1a8a8b50cc48241fd9dda07f438e402994c20cd444986631cf6135c2a28028950324149b48ca494f30d6c44e4a758f2a2984704830d8a9e0c32529c6dd153d28563858379032a4bf2186c65b061927ae16f825b02ba2a3c7eb81f72a161b1432c489f8a2e1fd43fb87ff2242227c47793e52d6e14da4d8c1f90049254e9ba91b6925f0b7c53c4093895e007c0498e849237035433296610aba5f8a485d21708e2467454846a99dda18c40dd8a750d4224bc36b41fda37a1954a898eed06ce05743ab86a10d5206ec18d81fd294226c2348c3332bc115162d8869689f304c40978b2688cf155418882e88867298433194051e02135c3148f2d0d211076530875f0c6206ec0a7892f06f107763328a9682e30ce43658ee705be096cb064137901223ecb234093921607740b88093003e04dc3c98ce52a0a12bc553882b1d1904de0b8890b03ba024c00f84af09f227acb73841d28ca02a43fd8881026e119c2198544921728540ee81710126007c257832106d213e429989532a922d3c4858bed1e4e294c42c8439123614546a74a538fee2394a328c9d18a1242e1a18efb1216314250ac1dd003e294a4a9c65d142a145457b424d8a62093433180d512a60b3c21e41dd82e2024c00f81dd095e0da42998a81142e0d9c0c44a81a7422a042628cb895030d0c2628fc9022238424f5c4c50cba2dd20eec1710126007c0ee84af274232ec1a18fc90222384a0eec4af003e024c0b881dd274227ac53bc4b9195127ae27c919510b21fdc4728c9d1501077627c81dd095e28549d0878319762a4c68441dd895e19841b48533274227ac0ee87830311077627c8a992932035c21e81dd14ee0d0c4cb943708525fd254cc323175a0dbc42c87f717852a3e0ae8fd705be2fe4a6c4a6b866e5222523c3432ed528e63cd866329fa530a50ac65d16ed26c64d8843c8cbf12ac6c4454382622a62225c2dd259105c632f8093003e05c42a18a39095e0d9c27c8c1f28ca02a43fd87f71102227c50a844a947348ec2a1c181095e150a44ec79f1321150e0b8865f0126150c3cc801f2bb22a3c1718a4d08ce43d22a1c093003e57642a1852d2dc63b645a785190a8a10762628c4e82e3197c049801f02e20604257841d09f228e460f87fb0fee02a4440889f2dce112e6c9846726e210ce30a843282e314cc0b88188883b12bc60f85151b2d05c632f8093003e576425781710f3214b4672841d2dc6293444e851915ee0044585417189f2112c5a7851926e2227c3fb88e5143605c2155c3490555197e32f8a4714d62ffa53ac7950376298477691bd0b6e05e2535c4af0302024c1ad801f0a6657642a1879913223ada2a1c54314d5291e32f8093003e2c7425784f919ba347451c8ab30fea1ffc89288ef1e722cfc1b38a172a92300c6cb489d89f2291c44e889f224a1fdc53a91b915d52c7632f801f012612bc58e853306b6285c75b4b1dabb2150c0c0844b96e62c742258b328a8714642a1465f8cbe2ffe00f974297f31d5c19b948903ea0d8412d815d2a1a06b40d583790d7e5264844843c8cbf12bc5fc82dd0126007c5fb85550302197c5ff85191db1197e00f889f098a197a5fcc093003e2fe4257853109f2060466e8a390ffe23bc55994f12792365c3cd8c03ae2e364a5fcc4af17f22ffc2898519167e5b8c76c4bffa6e22ffc5fb89eb1b252fde1998bf697ff2accaec813697f313e444f87f714720ccc5e18bf78f3e5c3a5e1c4c51a0d28e69aa8cdc934b0c7c18e8c068127024c00f8a6887db0cdc0f983ed1785213e12d835f02ba26fc0fa83372a1a213a049c4af012520ee1878301053110be40e887c8127024c217801f1076269425c88590fee519461f49a5b012246e1ca8c0e9077246c217801f0a2e20ec011885910be1fdc441937128ca313241dc347134a008c42c87f71056445cc0081051075269612d851709f20c842628a3917da0d74011965d10ae216442f86492242220cbe585370dba269416f80d92822596422d81fb1412175c3a44bed97da145465d4a398a2e13e45fb885910be1fdc441853728ca28e46284bf7a5e2296625c8c3e8127024c48d842f003e12bc5fb8a5900452fdea9f9188812710bc00f8093095e145c27c802310b2217c441853726e228e471a4a598a2e217c4418a47a6e22932049c42f003e12bc27c83470a2e008c42b8859224223943be84b90c92130c9b597391b7a0c8c0498762934b28e471c491b885e007c25784f9068e3a6c464c4b919f120ee365891a8ef72694365960c8dfb074441d44638f961faa217c42f003e118c37e877a909f0b7c365950b2d06066435f92fa8dfb007c0c084af2fe22de471b9371113a227c89288e52372286c6a88e3d2ef6213a231c42f003e14cc2318189095e145c27c8d9308ce4dc45238545113e321c60f88e506c6035450d91771b2e192400a88c91a39118e25781810a2e13e423184b9098a29342339371148e151444e889f224a23946548a1b0dfa3bf48dc8c0e88c7060428b84f914b229349b88545113e118c57b87f719922baa231c89d113e2bb44b287f7270e) (q (ReplayFast.packedGroup 6 0x823bdc3350ef531ee2098aed8fee133e51694651bcd00860c484f105ba096c1aa8335041a1d5466281ed2bba0044700850f00421fd45168e1c80433314892961f1e3202ec7188fa50042133a278c189041a13c463d8e07001a2bb467d4e7b86561854a328b110fea07acb8d4e079c0e0032576ca2d15da1fd2703c11f021e381a704d4651779381e1c1900298f75decace44f1831213c43eec7ab001913c663d850f0312083449984f1023e3e2420a87dc98f70624006838318f6349608f873298f733d40088c6e89e30d4c3a9835509e207b432793e7243623d447c8127025e20b468282352eae00340de825107060b42499c755198a0044700800d082a143c3d58e47096638c4293910b0fbb133c06680d31022009422283a72aa913c665a90f9198110c605d87dc841b058c1068c210f320d6c62084ab1896093c25f8c56841b10c4106835b0f3214a4499824f19ca13c4455cc7b1bf913c62788011097e32aa278c4bf1bcd0836218894108620834455835b0f322644278464189663ada278c35b0f320ce429693d109e21e34333876d29661902218c20d02c62d046928c89086234c46bd443182c6347c1a594650fea44942188f191b2134960b188ab1a4a00242b48d39ac4e3672692c163002235ea106c8ab041a0b742aa4cf78036003cb60420d841a058c5a088ab1a6215a46448d91069e3c6440187f7145a361a106c1631af618540b18c670656519400887fb191220941068ba691571b4c0c4416382c622ac72183471d32385a455c8ab02c633dc6988dfa94af0d0418f8e089157058c62a8cbf25e22164100c7f7145a385a0b1c1631d3a31020b1c32119ee0da43aa8a5702ba22ac0b180d51a4a39ec28782011c0e18d469c852b1d3f10547d284f308e615ea100d6ff2c4221643fb95d11a7e080467d4e7badfe393e74c8de69a4b295c0b188ab19ee59c41908d33068239ea0b1c8ab14ae0c8467b8e4f1a4a143c1b481631d13381c6e7c0d70a5e3a7a692cd33193e380438c88571b9d058ea5c8d2510b21fdc744850f02c6027c06b8ec882c7058cbfd810f0996344c14f8c6e9d9314bc9628e9fa4e6483436a4d378a1e0d9c69b4e4f9c9e143c4558a570eaa3a7c760c0d708913a7e1b386a69d1735541008d0e9c9f33dc64f8e4f25e122ae52b8cf71d16143c4558e9581aa3c9429792e1082a117409f81390daa204492b93db23160e9c48948ab94ae33dc745850f115624d61af80d70a5e234c20a845d027e04e436a8811241a4b12455ca570a6233dc745815d1d2a0ce47fd84178eaa143c0ae841709e6035c72b845d236a22ac8c5893501e13a56a78837310b21fdcae88e5718c212cc70c4e8b9d3a379a100c10f04a60802744ccf51a663826087976b04a63822742c19f15c93a0606c8fa50c924f9470e4e7b86d6393e42c87f72ba2379a704c20110b1381e19c98251e55373e1b691c91ac70d1c6624d5b882a1f7269dc4f309261b5269cc3630a1e34de3aa86a78a5e1a9a692d6ff2c412b2e723955d19811a9e0ae841501ae234c27986a72369255628f96fa906f02ec20a85270fbb442c267c5271f4a1b5490683cd1a49081e3fb97fb02c6133c1034569867214a42878755082a112488580cd01a6204401292c5088a484c028862300a615a44618ec10f221d9c3ee4201906e1fdc0b3816304e609dc267820504022b2a224c5290a1e1d5420a92730daa442c46b83cd1022112490988cf118611cca3989549a6314b4697c0d92cdd34a66aa94871c59349640892c49a2f2dc42558b6699ef33dc4268d1514ae447c62584ab188133de67b884d14eb30441a08a749a2b316c1a38a749a0f2c345198b1e99ef3cfc4268af918ae395c98e4cd79a56554c6eb4cd3868a20aa53ace991881285692e82da93cf147cb2e40df861e097c06f49b993ce0dba0b8c7a702e11c463ca89b92605053e530879514ea053c3888a1499a33e74a534c5181a60092106c86d0eaa082c628820c81eb1d9cb0640a7ad4e361a011c321068e1d4c01188590a22147c1908507068e008cbfa8a711da2215c05380f5224a000c0ba46698f2619a2312c7930c4932eeade90ae997307dca964caf86c25cfa64ec8cf0f21285e1b0919725f646743c8495f88ca546a334c3651d02135c9ff878d0cd23a522b6c1f306ca0cec00a80eb01a229248a591d5178a39cc2b681d112bd27d619786bd2d4e4544b074959835a2564b0b44d389a605ca218cc2118ce519400886150ff63224440867305de35b4232975d086115a63338569119e1f6e46187da8ed307d49d846c39822004463c4625af2a0cec7668a1713ea0c1c31291ad0d861db2312c4d90c4a39cc3b48e950d5920d65c08d59106a316a63dc011198120d641a946498cf02a461041918322064c4244c619c1a5a9c6824c5199be07ac19c8a3291ef193c47b4c4da40a0ed261dc32f0a365eea618c64f157922a619c88a8982f052c81d4c158f364f2255cc14b209523de47c882d11ee210c55c4c13ae5a39d209bc137290d303e2ef862d0d310cf629287a106c24b943c7833d0e161c4432a86992492009a605d30121ad30263638194980f5bf48d1869884231ebc1084c058152577ca3243898686094c1c492f098074bbc05d958a88671e5421946a98f2a1aa25ffc5072f492fb6140968a97870cec31b85850ee5) (ReplayFast.packedGroup 6 0x1fe4412883904e609e417c86af305e181c10780a91bfa04646f3420d8f5e174c5ed84b319962f4a07ac02102c61ebc19a85d303026084bbf820d18022fbc62b8af91872141c9aa89950fea312cc0d8c5b0a3e3fd407a420d8ba65cf4106811f09c10836c1081810ba62f6c5728e090fea12cc5e9981b17be147c7fa8bb1097a2f220b1c23b1842337c5d3819f064a00840b1820d0f4e1c2c6bd946518ce141c3fd9733104a0be410786070bc346dc186cd87097a35b2106c20d047700840b184330476316c18685e08e171e9c287862f2de224ec3b545e1868e300418e82ed0ee226e4bb78af889c3043c845423b8042058c11d830d8f4e062406a8f25123508ee0108163086608ec6898d0f03123bcc06a8f251a0908ee176802102c610cc0c480d51e4a08ecc1d93350e6508ee5ed8bdf1de62f4a0b1c16319be043c6108ba7033e32240f68325004230146bd850f0c5e08ec3d3876b1b0e1abc99b423b82c608361068c2082c722ac0b1802109c208ec2f08201061917863d3850f0c5e1dac34c811f021e1cfc801423b98de4bc411d8858861b5dac9788d6284032bb442c416384020624176816300421e54530830d1dda1c2c0ca85e106f122ae6008bef18820d0c4cf45e18d321784aaa4821a8c2300c9f247719802315c4108c4a840f035c4694201868e08046878e9b0a063862100c32103120d1c1b7885722424df442c87f71cae31820b1ccc518b636841a189a51a26008497888591056081c700809f0c5e594c9078446804300843b88e4318aa058c6cd88ab1aa606045bd95530402200a480d3451c7d22ae45580210ee2390c0b18d9b18aa06045bd8201082522ae01081631b3622ac3ee8e3e915700845ec8d0d18aa046470b47718042058c6cd87711c7e276470b84ab1c551dc601095d48c472e541298b9c862b03642938e9e826b0b7412d97790bd256f42d88ac8814f0d4c09a86f123ea591a010c1630042029c0c08c20814f00840c080a6841733146ac81bf17bd029e0108755062a029c105850f0ef5082e0b1820b1b42029c68f834d00420c5406a8d7b0c2a519405487f50ff6448444092f51b22361c4af8d6d05de558c47f40a780420c540b180a70c461d5419c948903d60cac30a8b10862b058c01080a7041632240088d7b0a1e3a22105c20b02c60c5420bcd9d097e361a105c1630042029c64480111af6082c7608d36841714c419c8755082e5222053c021030200840b18755014e082c6bd850f0ee21dee1b180d502ba14bc97084151a761a9a3b8c1630042029c10586239af6143c74a43158eba45c4672420b8c2a337c63394650ff620941058ba6814f0c540b18cdf064a008464481ed002235ec3b88d1f04a60d24b9b91570d5e188c6d0875310921fd405346238a1e1d748b88eed2de21dac31182ca8ee3058c0108315191200446bd850f29e224d218ac163041b337c6ce8ba71b0e046635c81192d4e457c9ee402182c608340108c2115f20cd418a84bb0f560b8cb49816318421dec6088c5b17de1dc45c7477b85c6096c3bd44bbad86315a18acc5b02c6308460083152ef63044b058b8e862b0c546008c5b18ae43e462584bb187225e49f288f50fee5aba25dcc5721f2312c600850726aa1fd489093e50c920bbc07a431582c630843ee8c5b17de193c62b90f92c964f9c90d8c4b11f6049c40494610176269c07acc2d09763102010c18900420d5c07a8315115523665318b66804300840c48b0d01ea22ac3d58a3f0a1e00445ae48ab804210c62188b7c8f7b1d4c89088291092294c3bc4431897e2d9a0fdd70d21c903d60c480211c0e2c7a010c18901ea07ec1ab8021062b1eac4c84021831207ec10680212eb210c418a87bd1aaa554c40188090fee23ec51695851d0238b23dec51f21f24d146a480d91f4a34fc32495e314590c5618a955310061fdc9a294651bf90c561ab8e7b1a6507ee07a820d0042062418a87ab147e143c3de81fb106f554c57688028f7b33140088e00862b0834010875508620c54287872d0a3e355463c90f903da193c6a4883712011cb6aa9880911f64d149f38cc088630834ace40f58042062410680f50fba10c4396971d2eb20c943de8d552aa63a2c40147bda1f24d146a480d91e2e5552396c43106ae5c74192872d14ce58fc7598dfc8e5b34cc6aa946521f21fd46a491251fa60f042638cd688630cd46ac8d1304a610c428784f11c8e1eac70e97850edd13c65318e1c88631f747008d131ab204b4bac8e4728ca141c3fc89a910721c9c8ab40f580420624106875501ea13c428787dd15961b0c32793e7243623d409687f719aa5a9c21844f181ea008427881888d8731e46378a67198113c600687ab062b22ac9a281fb8d8634ca07ac20d12660622010c189066a13c412d82dd0ef600844cc81fb2d7e1fd446c80f5099e3e7c35786cf145a38645e485c90e5a1b7465d8ac883f706242788021041a387463d8e01145a1fec412835505ba0cac12d83350eaa0364be081fb1db627da0fdc755062a07ec0bc96110f7931ee1aa82dd0656096c19a87550c2a5194054802b0ff627dc92980d9104a07acbe0820f02f2549a010c18909e208340108c7b04b60b743bd84130fee3b24565c91921f2448c5654ec98a1e1d5451684318a3e32ac706841503da193c2938431120131ee0c484f118f6))) (q (ReplayFast.packedGroup 6 0x5a5c10f420f804218c419d87950d5214fa0fec19502e2347c6bd81fd1912083c6d08cdf04a6366c32797231b22141c087832702ce1fd4892955316824d9c186420f8c4a00820fec171032a347c6ce843319bd06560ca826a8183018423180c0832b05c4010833b032a07f431887a722de1db48db84f50d5e4d543fc883922ae08ec69f41fd832a05c4010862503fa0c74a5c84ff099e083c14f427981ae1f8c2ab89ed0d25083e2658e9a832b083c0b8c02102e218c40ca87a7236e047c45a827919be35ec6c38d6d021e0e64814427982e200840ca87a70c6246dcbda8171032a0084087831d0f4e18c40dd81b909ea135c357818906be4d543fc883904f2067411080ad016203ac35f817e832b00840b88631067600140ca865b168106560b88005004218c419d81950c52196c58f4629868e0084318833b0c52196e1af80d7040e04fc09c81250442088c07880450fbd18a64868b5c832b00140b8862906860652314c021198a1aa4586419582e200844b4819482e305c400286291b36322466f8d7b1682043c28398190fea448472b955d1b2118a60028171068e13fc31484cf899e327a314c37310ae44849cf955d09965d4458f8e571a0918769f397af11e913fe6fd890d1a1905c60b884ff0c3a3684a788b408c3b07f4a7891311a2d07f67008d1303fa331227fc17109fe26f46d044ff868a26f40ca44cf921a31ba0b8c171082d12ee1b082b58d7e081a0b8c1711bfa343c66081fd868624320b8c17103fa395c586820116cd07f613581fd022909ae67d8c6f04030d0c74c41fd8a0e3a6c17a83432f7a32aa0cace01121a344a0b8c3451c9e0d14115890d19f5053e6a987751a662cbc63c8b9d0c9e17243428243084a42fc90190c281eb23dc9e24029816a3bd2010c02101ea0ce4014982113b6053c68a8c20829f008407a80290a1e18bcc129821082e03d4014850f004218bcc12814f02e20c7c1a38e9906de386469f8857032a1b9489087790c9229bcaaa414f804203d419c80290c5e143cc1087550402361c0fe814f2c3508060b8802101ea0ce4014850f0c5e60943aa81fd029e065470c84ab1c5907f6010814d005106561a38ef31d3238320b8c02101ea0ce401489db304238746d081712dfe3a620b8c021005203d419c89db0c5e3874287875502e2053c2558e3082e30084014982101ea0ce44ed8da11c3a09ac74c414fa9123c9407580d52c310536c108188805303d40108029029a310425f933b18ad053601480f5004205343d38ee7188212ac62595b3032a17646c0414d80523104014802101ea30840a6843518b5053662b8711263900a607a802100524cec010802901ea1fa40b8814f1af6379c0a6831f2be5053e0a7802903fa0d34100882b1b0d08060fe834d095600843d380f51dce18a430e86cb040256cc24281950bb21d0a100c82b1b2107f601087a701ea28fc26d84d71dce181c0b88d1f20da4ee463c414f804200a43d380f5147e13d43f481711c023874054832b022205ac3fa9125029e06046d096ff1055053e3f481711ab21e9c5c09759025a20d471891c702dd00a607a8021029e06043d78999005207f45be88371aa907f6014802101ea053c3d7899903020cac25f8de71a7e2d9c28380a924ee554a0b1ceb7096653b2014c0f5004200a4388959c805303d40a780210f5e26640c0802916fa133c92a8d2880530ad401080f5029e1ebc4cc8181005212ec267970306921fd425f91251c1a3c645b3414f82c6008407a8189029e36846bd8d9d03fa347c1a686e52c3a51943fa91210ef2192406b951d098e35b20fec1891cae058c69c414f8f2a053c0fe4163840203d40b18189004213fcace81fd867246f4388865b03f913fe07a8021029e56720b1c16304030c7c1a3820106dd058e01087952976058a278c85906e512ee6608cc50e2258a2211c6650845119e0659426817b02fc05e87d0866b13c46ac43118a4e0836885881080774e6c223803b0f1904566f384a91be103d601080f5062206043d79821022a30046088af91872094c096834b041a310427f84bd13525a4461686dd1159083625d811580420c44c10818101ea0454106833508ce2c7c41b8d128ba74954b3f4467804203d41888181022a083419a9821021e094c1928467099e1fd43fc91251072554c742827288cf387470084ff125a2f7a19ac11f066a1ebc4ec977f2cca052cbc7810f1fd2067c5728bc911b62f4a106c11500420c4407a982103020834ace973d099e1fd43fc91251072554c8ab8b670d722df2106c11f030260843d78467101659940a5832b099e5e3c1ba8253041a043c0f683491d260bea08ac0210622608407a8d3303022cbc66a87af2e0634fc08a811f28ca1fd489289811ab224646a4851f1a7e34cc7fa8d2b180e0e6480243118622308407a8a74862303d41888cdf19aa3cdc67d431180420c443d384e1821e4c22188c31101ea347c6ce843394c6361a188c02101ea083c52b8d3f2d4e1fdc42c92f118f20c4438596ff105634ca11dc4bd1a55083e1738d24841b33045318caa82c7519470040f58042058c2e981810f5e608407a8433041a300457c8c3918b6141c1a9982b1996312a106c4330f5e0604c1085d3041a2c7c67a8d1328ca0d4c3fa91251e32332c682420d841a067c3d783253042174c08784cf0ff6) (q (ReplayFast.packedGroup 6 0x65a08ac103019205fa067c293237e087c11083090229025e0bc948903ea025c06741798162527a067c1f506be135c26c86bf248a033c0bf409786be0a4c11080b10d7e025a04ac0ff002a0254175821102c64284295917327f20754a528079094a003c7ba96071dfd025602580ff004256fc00a815d0eaa096c1af80950d8e058c8268f25028603b416a828f2b51025600a80ff0042012cadf825b02ba0cec1af950d175e1d54a4481f50eda1dbc10a84f521720a74082809502f20b04103417986be0784ae2927d0086084a04acba717be0d1c04a40ff8042005402581950c6203fc36386cf04f103fe0108015009606543ca827502f20374175863106763bbc76f84d709ea06ac11d8299060e0c3c12e82230192027c056817f148a099c07f908e8477012c01081950f2a09d40bc82eb0c623b7c0d595e701ba041408e801b03aa08ea133c20b037e048c5d3423b809600843188edf118a3bbc27a8795012a35ec5d381bf215a42a4212909e82f300540ae804b00420cec3aa825b06be5224a8681f5047605e413381ab051a1afc97d85bf05a1099e025801506be00840ae833b04b6543411d81790eaa52240fa8631044202c435f809704d6099c96442759912331421a8caa84d716d42dd89cc84cf012c36786c7002a0d7c01087950c62057419d906305724ab49468692812f096c147811d25f6025c168423b8eaa0ceca4481f506be096c3188eef09b2135c0a781ab0d7e05fc067924505161684168414f84424d4c058814e832b00543e1819505d622f4847821181ea03740df8ba71d3a2f220cac0150f8650740ae804b00420cec12d8bf92a1a08440ca829c84271afc8314211820a105c1b9821110b21b6c64f421186860dcc74c88590db6379a0f4ce991791065636386cf0cb1053e8df811581d605fa07acc89195652e474c40dd9a3e52e40ca40158096008419d8755031200540f9801706ae2a3200ac02103120054025811501ba2a74171814b29ae40fa06ec04b002a062408a80dd004256fc07a863117ea06ea06ec02101ba058a08ac189002a1eac3d7879901eb04540f48b0d17022df457280f516f5045663c8d531aaa34fc6ac8b9d0c9e17240a7811103f604540288c4c83d356743968900832b3a6469f41718b6e009a00ac0210096062416e977b067626643d781350aaa00545bd8b7d26f62b9200ac04b0042266400a82dd2ef61ebc19d8135032a104c3fb81710d5e1d9c0f48293118a266416e87551db64f7c4fb8213200642a4b7b81112a0d07a60108221013e03bc4a18813179106567238e4326f62f7a0b8c2dd04b62974b4191bf023a287c569809780364afa00ac755002a1ff40688938812b3a647688e1c809700840258095042206043ee804b004202540b8819519aa343c58f93451a261e6404b8d05095233ea0cac021009605c404a835703e6065411d825303d223645be41e983d2594211dcd33165e141cb8d96a4832b05c41338195012905c6025809506ae00840f9822906761d5400a856d01a224e458e8bc512d607440b88d072ae6344a0b8c021009602542b6835703e600540688939137e094419d8b1d024a08740ce823b178a25ac0e8957302e22d7211dce0102e3141cb9940958042012c04a87ab2f2a1f743188a06812b012c04a81712e7a00849b6875f09ea0604318833b04ce1d4c13a95e704d608ec6aa426babce008413387530ebe13d4318833b2db608ee129823a84cf0cd47234171812a012c0b8826719aa343468981810e5a2c7a133c0950096099c0c0827504d6355471f872d16f909d63618b0c84d709d41358d5284eb0c9ca488a670fea5ec45ae426b9a6618745974267812a05c40258cc51c023564af385070302094c1938b8126aa04b43fa912509a620ca107cf0d23fd05c6369804a812b0084025833b06aa025431887af037649c41c286992456161436b86a1041e33040b88640841f5cf43d78021037618c419d927106aa0e1434c85850dae1a84915875f09ea06040b8864116fa2654716417180421d7c26c9218812b012c0c08171012a31bc6868d0f1a262c7c87c864f1a0a486c9f2812711f62024a3080bb134e131c6764115a01a480c80440958042012c0b881ff041e38045ae8115012a140c6f3420f8862008402581710a0e07fc1078267012b4d543fa9121224a0d543a9967f27ca0d4ca309351024e1b7404a8251259a0b6a04ac5a326aa1fe441c8375021e0c9cb99827705f606342bf869d012a17e411787ce84cf05c4ace420f8a0e4d543fa9121224a25541078919196a4e7c715420f998a265471841718042012c3cc841d0019045608a8dfc809705c40258cdf004207cc1078d1f032a36840c4982901aa0d8c6c88267048d012e010817104d6062474b89270096264c0f9815d01aa0d8c9578fba84d705c4010826b0cd2083cb7f82751d3233ea13ac02102e209ac334820f04ea07cc0c480d506c6091c0de95c314d909d6b7f830c84d700840b881f3041e0b9c13596ff0f860c340c480d506c609d41238d0f1a26099c7798d0484eb094c18e8f1104e90c3666a890d1a6509ae0ca8170841f008421b801483fb03642bd824a832b4e840104171804205c40ca8c891af607f43188507041e1e9c2f0420f99be347c010863104a60d2419d820f1b421d4c11dc10f064e5ccc0b3819d0fea) (ReplayFast.packedGroup 6 0x200c4038809105a23ec9088a3b10a20fca226c01f0a323cbcaeb8a851e2d10de20e801f069e146425c84c3086e23ec404817501760a3478b8dc4886f12e421b82712e124f9c7104437898a12e479793e71c3d107600f834f0a322764aeb8f1714de02ec3248175100e20b49088b15016a44dc3848f4c882f09d40cb80c1082e10743da801f05c628f417d44338d2a1a5c2ec818a8863245417d441d93b2007c13884cd05c64de487f8ac311ea23942e6833110a2331a20bc0c129150e665c18ddf17090d663308696866b145460e431d8f36105480586610a5a45d476680d308ae1bdc504831c864b07b49e3431d83161a3a186c82f19490bee261911485f356cc3cd86ff107a1d3c32a92b7004e177c3a142db8672276a168c0b50ed210547d294192b2600941e58ace8487193c12142b98c260cb461842ab819a1162146c5270eaa143c2248d5a8503149c9fa41d5925e104a0cbc19703a906e62948c14832f030452d827514f21a0c25784b9195212e40498271032e32cc25c809305c60cc40dc89ab18e906e609681b9243509e602580f084ef168450f4275818248ea138c50f1149075625c8c6a818306040ea80c1046f12e466d41c7838e08da133c3e71fee5a8a0eac267018207520f4c6cd119d07560c081d5279906ee0dd898683ab024c29880d724e619b41b38207082a116403d88d70eae09c419b80b503aa27ac0f497df0d4e3c342a0913309b246fc5e0872f28de233a0f4d5b3256e07a2138c09300121e0c0c0827104ea12bc6cb8c1f1b0a560444d42759b26129c6c442718126035c0c0826b9e2e6042133c0930182099c13581810a66247448a981084d70604299891d26ce6042133c0c103024f3211cc35914f50306060823901ae099c2578c6c84cf3c946348f3718d508ee32498068473024c06080d704720d0c7e484af158d08e678b83431f92130c4a642119d3233f20f3c0b50c665e2c4e340c1812603040f384af14ed07a629580d70daa0f2c313821083cf030406b8f172569030626280c0837714c41b380d70daa081c78b929c818306ec04980c103ce07a41a18fc90222084e2578e1083d315a406041e786721e4c35280928183024c060878306d214cc0f387c503d24dac77686dd066e0da40e082eb068646547e4885710b2044441f93471a862f34128936e83d30d0c7e481111c49079e0f489eb03ce14c41b38343232a3f2442b8111105220fc2578bc71a7a06fc06b8415040e1174093864929460aaa108c0b501ae5eb481341e983ce0d0c7e481112e69079ead98921016a0d9c06b9027119e18e41d59292818305b43c181e706d214cc3e291bd0c92030427d8343040231149c88e1e81830c841a18c6303da13f47e480c106e1079e04981e72e7213f41a184b9095e29349c88c3e83cf0d0c0f3836701ae081c78b813b02822044078808b008e1b8c22341e786860d9c10381410276204406b89210cda199c95b8f17140622f44eb80f11d0e612c14d874103ce14d44b641e786420dbc42f888309fa14dc8f38469307107061b38f2524821c4c0a190888377024c0e081ba83ab07d496f41c1816a0cdc06b852f24e61b542dc91d1016a18cc2239373094603c2060c85710b220a408387f724225e940478035018106ee19080d70376070463280931e0a1924af641c18126035c0dd80d72bda19241908f050382314c2538c488383280c58b41bb89fa0d0c0b681ed25e23f2442b885910521fdcbd280350142041c06086492bda024a060c2350472063c06041b98c9229bc95a4197897232c20cac50f147d05fe48a8cea829f02d43198ed7138d047612983492eae113208ad4f72665040e1928507180a0be4b9940f5868a465442b8859224a05d402f817281bb0d1451540db838208d42cd81e6819f46f4a4c87350f89025e04b8f77169d025e1f483f507ee3de204acf8107c63df203fcaf91d0a2c7a025c089010e0092010c96f21f50056010802900420cec3aa804b002a057403f81f3071e03541b18fbb296e3b4c12394f5016204942dd80791ce6036c5f684d72f9901fe00a8181019e008400a804b00fe213c04b862501ba03d4af38095037e557c84e93cf2b4d033e010804b002a01fc4278097247a0754082862501ba03d4a5380ce81ff11bc7f581571e91033e5d38bbd175a2f7a04bc07f0f2600840258015109e1b2c19d80f501ba579c04a81bf012e033c46283b514a218dc26b821f0612053a067c0210676012c03f8015109e1b2c3c980f52bce025406e81bf012e09a406780ff020645cc0eb93f90b6a0754a5280790dbe0454959840b1b9212ac6df4115a16a42a481f90032156228c85b41038e46423c84c90911ffe1d0439b8483212a426c70e83ef0dd61f4a07fc11d0516006cae540cf80420cec025807f002a213c365879301ea579c04a80dd037e025c39180cf053a0a6c18787410e6e087404f80ff22e6529436f840b1b6625dc6b640ffa0d242648488fff212a426c1f78270819f46fc08e801b04ba075414b9099212240ec39b813115be11f47064097801e02c40d581d5043a423c1878741053a010c7ae409583d22e9a03fc021002a012c19d875501fe56fc04a8631037606e414084d909ae05e404b9297019e058c08a8309044602b40cb8103024a032407786950d3201fc2d785ec822b05744df811503ea)))) (q (q (ReplayFast.packedGroup 6 0x3a8caeb462981da0002188c50f0eaa5bac20a82810621189606c89e88c3b118c0c445f985fe5fe2260c66508460364bf1441d883a13022f0c0b50c760cec8a545a189722c6a2cdc531237a32bc3e2457f9b125c54670456da24a44844108fc68ad3518432495648ab31a8cb92455589a63142138c6f104e104d619881348a830c3c5f64041808259f2192c3490649058e9b581628a6b154c3ed4511829e09b227fd5d72aa90e361a2838c890702c4241428181a60a0226bc51912a913560cb8c6e841309a410444d3815a1da2266c4d72105129e296910488df1adc9e143b78c320eda234d6bf11c5117e1a18b1288bb215c55b444d8c26382a219d1251df23c5a20ccd8d096e36a21f9cb19167a5c545a3438d86a60d3c647431da81e0c72148c12714e10a16062920d2369000e892875306a606440014195832a2a2a13ac1ed161d09c64ea92f484971354497422786f24bea0ead2c1187906c620a93b8832b1d4c2884003acfe000ca3040e1a4f616ecac940df8522089a063cbf11b05007e3ab836529ea0cdc05a801f302a266a00fc33703e602d413d84830446475406f8024802f024c29982690412007c0638189066e07cc1ab8017016a60548e740c78126106407080c704d2082424781950362225c16e825b0662235479741b1832a031c1348209091e4dac1258ccf069611320cac0c704d20824247801f29150386063982104d208242479228818f024c00f85330312031c07084af14990386063826904120a140d88f15003e0a1413880c721fe0d4c13a801f21fe56cc070833103a9038625c82e30662007c13482091a8204b479c921b243a200c8f386490dba4d1c8c380e104ba06540a342758a32317c1c688030fee28b471040c784d2082414280c703630d5c44e40c7818e06c42578a588363031c53480c7036209c4134820906ae09d420988e50b9a5ce213ac4af2e72173419688e32c7e12e469e40c78362031c1f9826904120a14171833104e210cc12d827508262abc47286af097213f4623832f0ec110ce1388269041213f422e84b9181a04b479c88dd2436200c33d983e818f0a14ad981b104d208241388433018e5c242e688e3224a3ce459140c78ab21c1c13a80270eb6031a219c27104d2082422e84330b99117625c84c3078f074c6e2427586621b348b441b1803e0f1c00f8cc7050a117400f82710362041422f95b904e9117e3ff88ef097217345b641b18d9a09a410482e30662007cb0b829b04ba06c40728f1705f5117614295b3003e09a4104857b14de0bea138c093050a09c420cc01f24750f1e25c84af16c90a16049936b04d208240e995d684f707e40658419015e027206fc0d101bd0656068819484f303bcb51424b898a49a2063c25b06ae0cc45648ad303a2073c09e80c703c720440a841d381b23c5a0cad3490496074c4ff413b84b628cc01e8296803f024c13482092a2e09a4104846919ca09a41048363003e04ec06a825b05be482450192e10a5e1b5409c93e91022117413c4141a4a6175a09dc4ff003e117c26982690412078c06a8469032a0d8c09d814125c258ec1e38f0d237e5aaa0a0c36302ba09ec1428ffd0b1249fc92981408277035409d445f89a609a4104801f09fe078c234874308de10dc22f953725c258ec12f8301094d117e06a838f04960c3c1809259001e48f422f446f8e8603541b195b32bf214d4381963923060c3c18089ff0a7e06c423784cc828318fc223413b86c657e40a0813b0a6a58e4408830f060203c429fc0452de514de7b6978921bd14d606a83632bf2050409d8a4510221172295c24b048e16bc4ff44ff803e11a479884d384d2082400f86cd0d8a15ecc0344cfaef22aba266cf5d300911a613482092ce209a410481810a6611a43e040b381de02cc9cc44a79e1a46fc22fc1b7053902ce059845e88df0d8cafc81410276126423783a708151296022931a88df26c4b18401f803e121c9b544698eaa11a21e3c30f1389007e0c0809304d20824a8b846f003e46220f1c0d506c605740f98337299e02d4a5b8ed2803f14cc3e28269041203541b1852b003e57e479281410276204422e8a4505d61b5494395d724c20f1c1d3804b03c64214223448383e60cdc4bf446f81261d54134820908d3143c231ce950ef5117e023844488bb07e496f44378aa6153c3904209895e082220bc7570a5a117a13acb6d145a2bfa104c275082e08248c482e30f6a42e2104c19704ea105c1048a4d086e0cc422e918905c629cc56188f510a25ce222eca79231110de0148092841303040cb8275082e0824049843714b20cc48c482e3149a13f4b9c832b03da0d3c3a8889b11c623ac4768849104a0dd41288a0f2b0e059a21bc271231108260498b73086e2ddc1048af706622dcc76c82e310a223d45618a7916f10826198843716ee0cbc3a881ed1136184c47188eb11da20941ba82092b720674082845d05c62b7222ed2c9052a57ec596443784e23b62219c8e5194510762ef862b0d31105e20b801f04ea10740cb834f086e113417195b30f6a458c2ab8432886f007c4ec87a30a524704494862b1096575a20ec41d032d0e360b991b9024e0e346ae441d869e0cc420e8437089a11748f38faf0c9e328c90d84b9098624bc0968d2688bb0d3c00f841d089a0b8c28c83311e2e29bc05d864902ea) (q (ReplayFast.packedGroup 6 0x246e9445f801233b2224c009192910ce2f889448863147c4fe441d868e26ba0a6c6070c5a00ac0a6441983e65d1c8a5416baa3205aa157cd8d055e12f46b9436b8f9a014456b42cb8e1e54ca157cd8d0596002415783c11b3e060c5a3836b1dc2486451081270dba36b4b3f851f06a620248eb88fb01da4aac3bf436b80120abc1e08d9f09b213a48da89fb2b2a02ec2b48dac859712fc6d442a99012147cb0442098b064b3a0ebc50d0f5214f208bc7590eb6009a085c5e50bc617743ce8ad50216075c9478a1d146a136419f836706b6288420e82cb022e082415482af9b2e12ac6c642a982960aa468d8d1d164e044427c9840855306fc81e812d02622cfa104c1170596178c2f2879d251e136420e8a3515aa177408581d709b228842f18a1d06ce0cfc27a94df04122cd44c28d4e84130c8c1b5885911ca610cb589544822f0b2c2f185e50f3a4a3c26c841d143a0d6c27a8a3515aa177408581d7156a149408b82a9172e08245cf42a99442178c50e835b06ce0cfc0a582a9174a106478c42a99442178c50e83070552199c46b878901761b7415741178bc61e7450e835b06ce28d42f28ae915c2045c573441990061fdc20c8bab2b9e2f3a20cd12510ae200c3fb919525f22e8a165c5e30bca1e7494784d9083a28741b3810b15aa28840a582cb083110763ce8a1d060e49f439f89510d5a233a20ccc75095631da165ca21207e04b40988b0a8553178c2ee802705961ab4362811f0832407c80082a91fd910660aa8159158e414c7aa8401091909be0df9096822f178c0858ad5156a045c6398e991771045e2f1810b15aa184450d88ef10c246545c883410735042e3ce810b022d08265cc8b9b1742286c8a895d0838f1434104411786ca4c82085ce79280102fe2c485e881570bf481a40918a120c8c3a897e52fea3cd41cd885710b21acc35d86090c2220a40c887f72b72042c08b826f1092024405587e50f8e1f2445380bf0c9a071a1f9c00916e22e04aae8b0c87db0024b8a8dbe878f02d4a2a4311813e3b0a17dc0092d423002010c0090c8e008203fc00900fd0a3634391ee84d71bec4f942638a4613ca11bc6492b61084e1a3937c84131ea4459417f8a364ea2060c361130d024e30986111835005e0f9833707da3e3c10e4009802e08240498009018212e4261817e841312bc46480098182084c10480930c4a0024299936b14d250b4c058ebd0ffe247447787b512a5084ea1687f709860824b8a80930182084c11b8ebd03a6328c6b4818105f508de04980c10012074c7d74213a85a12bcb8a832709fa00242998a691c1e3af444f891d03022d92104c2090972130c04980c1078e5ce2104c20904261eac270421381260304299936b03a613fa104c0930a1e1d5406085330c39065e05a916082ff074c675414d83e60d745e2819b03e60d745e2915303a2098c112821e818305340c08197012605fc28b814d0182601c32483272cba60320bfc17f032f024c0cb8351029a0304c03864912e61c7a0cbc14d030200240a680c1285a1fdc42c8a472e5105360a68683032e053410480930426168425c84c516d65aa425787f516ca4484561843116d1084e0cb814d0412024c27e85a106a250b474d87f522422b0c25c8b69167a60845b64197829a00249bc414d842605340cb84af285a1fdc25c8ca31951084e0a6817f80125d520a6c209029a084c04984b9095e08dc1358cf9098a130c0bf8cfe84d7047c28c84b9095e19741a78533285a043c3fb94f3305a328c736812d123a34f41709002846f12e427d84af04d6328c3fb93552b7233f432781552435084e10480930a3212e41a780090426340ca168faf08661fd20a6c237051a08240a68311285a1fdc6519738851b13f410484af051a09ac65187f726aa0c4625c8d00851b024c287875509fa082420a826b19460a04293828d0fee442c0669355102200948c584b909860e9c675426b919250b43fa84b922424f9c7074237846e002410997090622024a11bc00904265c24049850f0eaa002420a82810a4e0a3488580cd102200948c583a71f5d084e0048a68829b024c299814c81371e6c48540098caa002404d82090182084c1b988590fee31f2109c65d013700243188209046d002604d809300121e6c20e865a8013002427e9750801318c400484b9095e024c6c280d704d50026a1687ff11de0024a2e860709721d743fa9125095e024c13486310afe0fcc6c285cd1e72307468d981125260e949104009895e196c2988093013618c406b80090daa365c6c683c1096a35ca04dc09b0426024c29980d7095e112475b4213898a13f410980931a624d8474d42138c624f320ddc34508bd026e04986310a6606ec04d84b90425026eb5986310a66106425b84fd095e3a6c71c83430682333404d8d60896f14cc3188093095e12dc0ddc65b06ce06ea25bc4b71c25106631884188cd31f148dd4439a86210e232dd23b0c6318c432acd31012519061ad863b0cde1bf231dc1f306664584c0a91d28c6318c44a080928c630824318863b13b212bc464463b898a12e467f4631830218c44ec879f0c7650b43fa91252e2a12bca828b651e7234f2318c63b030250b43fa91252d665c54299816314b618c45b5463b895e50b43fa912524521e7c4ec81812a0a2ddc79c8d4e8c6314641a7817502e6) (ReplayFast.packedGroup 6 0x1f92501ce990e3d244e970836303e63c8403c84d30906005c489809f11b65fd24ffc0b50daa03c494983ff08e527f674c87dc93e323741cd49c5a5fe1ffc477832f2bde4f546bf493b865e271449d49eb8c0e2d146bf8d8b1b560a1428f864f24360c2c255812708ca36547708d7084872cf41218d8e895b27a419094e91d32141c74d8b1b276e12cc5b54023895a008a4f4c33f144e4d6a02fc64f27ce486c9ac805f11e924ee28f87531275276e49785ee9177362c45d8d7e93ab0cdc12f86c5052d025604a83f707ea0f747bf49d38eb61dac3b487e91177184445d43e58f8a11c43e04095812a0fec1f2910c89731ff425c49d186c20de48318a12939b1ddc16c49c796c235fc1158dea938b147cbdd43d5a0c2417c1ea905a937f43bc87984271f6d1e461a295008f1f1e44ad7878e88eb052caff847514411fce642834f1679107e70784b31c3d02760fa80ad013a107c90f45dd8bba056c0c38d7c82b7056c702834717d1056e6f489bf16be177425f8e0315aa34d409689c5022257443fc84bd0fe636d40ad810b01025c624e2cdf3064226fca748b5e937f060c2ee49bd86423aba4dcc1050ad526c625585cc9357005445549a9868e44624d3c75717f25ab4535427f84fe39ca3dbc50d1d4d1ec62868ea48f575c543d8875b11561eac2bf47b18f62368c3d48da48f631edc3d88e4a934b0494924499b8c2615aa4c3d0e31f22437a433cf6507e2219a3fec1830ff9260698588588ffb057400a85330062261c224836301aa26048ee81f3048e06f40c087610a12266c25b843d024e269442787fd2ea2117a4d2c39514da2164a87845e933707cc01880150a66266c42783951d7a2164a7c845f140a4c2a4cdc0150a661ff44c9cebd08bd26064c08015154a14ca4c3c181002a261c42787610692262e74c882e930f14cc4c3898b130214241a191952722216457e91dc9317117c0c0876106863ab24c3c533091a261c22f914911de21845238980930f261c1a18980930f096c2998677130e260419791c9145621649a3833723b9261e16e85710bde1f1486f498183021d824bfc1ab23c124ee308893a92f30d14a2d948e92e7005478d424b85be096c42b824b10b125be1a9982a92db1eb4286853c92d71b2c0cf86fc82830d5c198825b02820a5a4b4c58b052d029633686a90c2a184c3378f9f0d1d000e44d8eb10ad6238c052810700051af6285903882a7414480c81531ee511367aa81591fd907560ea86bd0c2a113235ecc7f1c091ad653f8af30c262d8a189cafb16bd0a56189803d0529190612986bd22a911be78d86b50d9509ce3459594832f094c0878272803f00540cb85690c0e142400f8a0d1d761dea00fc1f3066602d410e819d002a15a419781970c0e4d943b7945d11d220e44b487bb003e19043bd846f0f0525a60f98333016a0874c0a8197002a0d5c1c28a4b12c31dec4afc5692d661dba4aac29b013e599a4a9c0150f89254644f885114aa1da24a6c6df2d46199a4a2cf1b0dae295437549418c2215aa49dc32f143615ac75888e3006a44940c8817317ce05d2010c7c5004124d62b4876d14361e22499c6310c22196a497c5e9239a56da1f6c53307da117a494c2ff2a8d11ce05a8447261e60c2168d10b08e6233c1684709816a18cc223421184222c840c18708924f14740978aba8423249c67083450421249e0c3870880130024a7146238012188a105c00904150056004801492430024633491b801225ba48ac00913a524060048c58918f00244634571801215c247bc0092f0523ae00494d6801b002400648dd8012534a46dc0092dfd236600495dc91af0024a5c48d580123522469c00913e12326004898a916b00245f748b380122c32456c009198511b6004846c9157002472048a580122ac2451c0091c89227e0048dfe913b00246fe44c98012132244bc0091c19220e0048c7890bf002466a4851801234ca427c0091a55212e0048d1e907b00246aa48378012355a41ac0091ab120be0048dbe904300246f3480b80122d9a403c0091a7d1fa60048d868fcb002465547dd8012386a3edc0091c391f4e0048c4a8f9f00246e447cd80122dc23e4c0091be11f1e0048d908f87002471647a7801238aa3ccc0091c5d1e560048e308f2700245a8478980122d723c1c009165d1dee0048b1e8ee300245a0476f80122df23b6c00916f51dae0048d9e8ed300246bd4761801235b23adc0091b351d660048d9c8e6f00244e8473380123002396c00919e91c7e0048cfa8e1f0024682470b8012337a384c0091a191bf60048d0e8df7002468846f78012344a375c00918211b8e0048af88db7002461c46d780123082369c00918a91b3e0048c408d97002462b46c38012258235dc00917a51ae60048b948d6700245c946a980122e3a353c00915c91a960048b9c8d4700245d3468f80122f72342c00917bd1a0e0048bc88cdf00245de466d80122f62333c009176119760048bda88d70024235465b8012327a32ac009196918c60048cbe8c5b0024644461d801233022eec0091bf517360048e168b4300246a9457f801238fa2b4c00916fd14ce0048dd48a3300246d0451780122e02287c0091c8513f60048e0089f7002472444e98012391a262c0091989130e0048c5a897300246e844b78012375a25ac009146d12be0048db2891b))) (q (ReplayFast.packedGroup 6 0x5a0c027804300a20544357863515921a8c409977901e2045c11e80de8d4753cc3474635859e1264398840b88162532312c187002a096c16e833115a6189431a87b50ce204142b594f30c0e1abc14b968314bd19c612d938a8c6b0b7412d8ad3030e00540c083310c6a1a9c3b6861310da15ac082872f2c2e27043dd463584b62b4c0c383310c6a1e7c39781051366266c287463585ba096c0c3801519920d7409a87bb125618d43e187a726f61aea31ac015066204bc259857f0c263aac82292532ce918965698187002a060434785690c4a22ac31a84fb0f3e24ac45181350f32172409790428c6b1b743ba835326a21eec47d870710123c643cc4625830e00540c085690f4613ec30dc4130fee28b43ee45f186ba28522d3c0170ad1153600b81888a875a9c3ee453181ee15a225dd1a32f0110ce2f88433075a025a20ecb071acd0e261c4902307de40aa1c4c3e307ae40921b6cd2d1ade3cdc6e042a5830603da12ec2590c5a0d4428c4259868e0d0c26240a1896e47741a680a0838757bc38f417982221c7a07bc059002a005c06b81811e4a09740e18179135620dc37d8c8106ce03dc11bc90d113d03de31280f7115a0e2478d41798386060412e80d71e4a016475681788387060412e80d71e4a005c6af8c8111b505e642f834114050286424833329f5016600a8181014201640e082371f42235c00b810c8143320402cc01701ae060412e8f2511b6028426980590a1e26ac20e839b013e181c05581791489016606b80a12a823c940c0954d038656cc12c85d907961c0c02c425989a60cdc06b87e3044a06b410f8179061229120e1c0150f7e064e17590b881ef3c5c0f340a18142035c792818104ba236c00b80f7021a545c74c87e4821b3a642e640f781ae3c940c0825d11b6005c00a80f713e226aa07bc0a101ae3c940c0825d11b613bc051c8b51056196a050c015030209741b380d71e4a236c13484bb0a62150c0c980150642060400b836d10ae216489088490fee23942d3818f2b723b3ca2e912f01ee04342bc869f01421bac12c860d0a9902860c782a50ca2229c0e188b90142028c30d45438302097406b8f2511b607b451b4531802a27f225dc8db08c73a643ed41938302097406b8f2508c6005419088db06da216447284bb0a1255143b1857911ba1a7c00a836d10b21fdc42b8829032608a446d826925fe08d432486530ca2506443e9181119a1b0439187bf13c912ee00a818104ba035c792836d10ae20a4c0386490469118e00a832106ce236c0c0884910ae0db6978894486cf1d4c3a884fa86c7184c54d8762862318d445f42b58e161fa4b8a876a84df09bc87583f521d909be1f783e921e1097606b80ad002e1d6c3d28310815b02b43ac4237802e32043ad40ad897e1fa200bc017030228240568a0f0dad005e5048aa5141202b400b88b5232a216410dc7f725fe1b3a056c0ad06c628240c0821b0ed21c2c3088eca815b060400a867706c6274c1b18017141209741a180ad141214248ca8ee510b2181c3fb81792f4a027c06b80ab204d02b60568363002e28240c08237064609741a1904909fa224c3e4425d8cee24cc23142378c5a1da428c8c3b0f8d032619b80c90441033e19b817903560326553821c815b282405680c91412005c1b180ad0436142406788d700160cdc00b80cf117a02b446b8a0906460d8c0c080150cee088c0f5939306da24cc308885710a219bc41494df037e08dc11a40cf815a0d9c3ab83631412033c10d817914d607d415a421b8a12118c3088950819f02b450480c98c0e118a056c363002e28240c080150cee1da4308826f015a03242cd92cf0b1615ac082810f134e1c2a064c53106ce00540ae884b117a086c10c858f259e46f4a4c878f019e1f1436e86ff0f8e5174471883f097606ac12e80c90d4610f4abe96a2897718b42a1870a86231d8425e87e8843722f442587690c5a005435181bf1f4e086c96782090b1a42442138490843714c41b3878f019e0f9a056c26f030214c41b38017002a19dc05680b1043612ec45e83110f1e033c1f386a28623086c1b180150cee060410480ef1eba1a8a137c18104de28241b1831084df0884504818106c61da4308801704dd0d8e50481810ce20d8c355426f8c5a15ac087870b17f21a8c42588bd04dd0d8e298836311821fa2355c0170cee035c2978dcf13fd19c650484630c0e035c29789fe88c7142419195290ec50d8e06b89fe802f287451989211412005c284836309fa244c3088ecb0ded0d8e51983471412248450e85091d7a3a64489871e802f4b841b181f31e4201e4a67867109a614bc19180d5002a02d44ff86ab002e24543038463068e13d43b18a4111da1c7c1ba95d0943b28cc50e892109860d1c51bce990d9d28ce0c08a33143a1b5c0f9963a86230c443b44a3383025dbc48e4a1d9412184c4908a1d0a1215ac9c8834702221f6a50eca090302283e44d88ed06ea4bfc3f44921941206044904951aea21cb2490c0150cee3c9c69893a111ba25443b489211d61254633b88dd0a125da4477886112a221344a24a09830200543b58a1d01aa282421e8321253e283ca0a4a09830200543b5832109f60d1c5044a1d8302284e00a876b064222b41a18a0986e221643fb8a08941f049c36e81bd059e5d3c41b4a09aba21f72503c61d2bde) (q (ReplayFast.packedGroup 6 0x15fc16f819b9d7a08420a1c23d018200543e089ab03361d6c2878ef30a121e9c76881431e4a041407695a8833708f44d5876d047e066c2bf423f847a1d6c06089ab0a1e0b7c10884430b990306060875b047b0b840fdc57f03f300540a9410d839e22aa060c0151356043416280c105be073c10840c186d20302086c10d042207464d581cf85461732086c10d0eda26ac191801506d22a443e294e923761e9a086c1cf087a035431883430219073e4d5801506d20b141608eed07ca0844284975083371d6c1a28ed50b99054e45595ef0b9904ee52785cc81bf03dc3e3406f87aa0fac1ef905680af061c000403d9c9a4d445c140018002151c03780df0dfa00f403780570dba06043bd81d10dee4d4447a88e526961c7a06fc181000200f4037832901be053c09d876f00fe1adc8a488e910725cea09dc1d1007a08f402b86dd26a223d43fb96a90079037e0c081d1007a015c36e80df0f1213f4418889c81bf00f4284818103a204ec06f889909d25af43b7413b80020d5c65388e3224206040e880570dba04ec26193510dc504ee28a803c81bf141445088990d95000600081f301be24e419981d1007a015c1ab80d903f204ec123400183a200f402b86dd00021aa43368685065e14240c086130ec613ac353406b8a1e1db4108806b0f4d000612482e1217201bc02b824905c2610c13382cf039e1c1c1c08153102603b4077800102a242b447b8edd215e0b2433e823f03f5054e00a93cb266a3fdc0cd8152849307440378015036d074602b87130e02058a0cdc26d11b9053639a868b0f7501ae284896e807b0054347801500de1bec02b810f00d600f40a68f1b267a4cd40cd900f05c2246a0a6c05706ae0ccc0f989cb22a603ac06585b722c2475431d814d259d00f601e81cf0586232c0cd8f1b066607cc164419b83fe1102035c06f002a1bec087805700d60b0c0cd8f1b033e5ee20cdc0570586073c19981f3127204ee76e82c880d700540358f1b066607cc4d1406b80de005437d819f20de01bc00a86fb05c207444514057830e01bc02b806b07060032035c18700ae0b8400a819b114601bc2598799027601ac00a86fb002a228c3478f1b03a304643ee406b86fa0d5c0f981d100d6092209dc1450275098e86c867b21b50986286801483a307441ae81f3066624e45e28305057507e603782e10eba06de3dd800c83371d7402b82e100de047c323819b030e246c0db871f021e40c20dbc2e100de1d7448d8647023e0444818419b8706015a09dc05705c201bc9e980d10be1015e02b806f0302061c00a819b036e1dec09d93630e6504ee37d813b03f24a7c37b41b78336061c00a818100ae01bc9b181b683f311a4a2e41b786ba06dc45588f70eda1424b5497330fea094417a912505aa3c6409387a72cfe24f428741b7821e06dcb5487f50ffe23bc8a4889b0dc61b2cb5f85f7098506de3478f1b088260ea0cdc19b0f6a1e8c0db8187002a07e4122c4fb047b5acc27441f98302061c00a819b0f6a1e8c0db895f2d7e1fd4b5396a90fb906de0c38015030201bc37d877b0dee1424b5e96bf0e6605043fa88e30a225fecb11945c83370d7462e838480af015c0378665033506ce7a997250291066e0c3800c83331b8c90d84c282771bec309821080af04ec06f838100ad046e285841504c5037e1ae938080af061c00a813b00ae004c08d80df03f242c433288dc827708fc96d40df80ae004c408815102360d745e280df030e0054037836901e201040448689176604ec1f684ff0e4642bc2e582110f56173209dc68f0d521ae4bd1866c81bf015c00988110236061c00a81810c9201bc076824505ae049c136813b088e047c1d383ab309e11840cd86d904ce029475c80de8277181c3448bb32402099c02a89b90d1d046e1ae81f3127204945e2914b043a475448481fc80af01bc02b826102360094072827b058e04ec09291e88277061c00a81b3028207e409d8199036d04ee0fc815302761a2c46e419981de06620fcc6890c8506de78d97150d9d0666087839082831bec39985150e5904ee40981530d1e1aa430c866e80af015c1ae82d3047e3b7418d40df8ef6486c37b406f99920cc416e8999030e005406f810503322b24569806f047e04ec357829326461a8c4098043237d01be0cc8ac903a2073c0c080df14622b4c0c3801513320b7412d833106ba119c49e806f21ba1eecb44804f02a205020ccc0df020a061c00a8999030233240cc82cf0c4a3c6c37194f31366130c3cf846f0d9d04ee0e7825b052e3a0c09d419981be061c00a818113320b7412d833119920d74ad580f9047a0a543c081f91b9a481ca228777252a0a5c03d82470c0606dc3dd87350332165420541b78f021ed438b8553036d07e63c0835d2b56005412d87070e1a12643dd819b0d1618d40768043048e07e486e4635881a102c2ca9306852b096c16e818101be08f40c38015133259640379191240d08f62db87152cb2481a06fc3311332096c06f872f05ba061c00a867081bf0cc416e825b05324b2414a8187002a06044cc8cc906ba2b2456981cf03a25934465877724a627dc2eb823f127a1eec037c187002a096c16e9659066233243da80df052a4b2414c867111962b244fb806f263e08f407840df830e005412d82dd2cb20604198835d08ce041490390dd2d12) (ReplayFast.packedGroup 6 0x4e84094826d15e1039e97080e70ce64efc94f40b3827a06e4059824d0522008c6144291849a0c84148912704910a46148824d06420d1c4b289c8852304f4190824d0a3e0a7c0598023192102ce0dc813d0ffa04a4285841505222bc41e38029016a2d5c55f8859232a2c14059943e852326b409441b9868e21341b4841d025204f41a3962110ae1ff473281b8827b04f4148812926fe0d1c1b48435185620ac48b841c85230a4412642c183062d32148c2cb0646147c09482c10a4204f4893824905e20b1c3d9870705760a4424f42f1868e3a6451781ee85970d1c164ce991b890b06160824d8252060c1a381b99d322d3209ec347263104ae0c18129802a14cc191824d0f2604ac41782c9025212dc920824d0f260d1400a853300621404151845f059606e4548847100d604f40a285bb272247740929815262d0b2e3c983451daa0b1a126c2c9025212dc25c824d08920d0c12082c7002a0b2c29942c984920d044c54129825203dc09482c9002a14cc1a383230f9e146c4d4965d0de21924124835f002a14cc06b820708b63ab49f4825b08bd04a600a853306461e4c094812ba9d21f3a094c7930a3e00542998347064612d41b78a711352597442b8859025204ac32485a3224a1fdc472946101763e9430b84ae85973b5441742c9859209241ca885722424bd407b87ce8593005429982c9058e0b7c4c942c99de6395c3e742c7891a0b1c0c38d70858f0b1c6e1822b16a90b1e0c1848c85830d4c1908e9929d236f20f7c323068e0dbc42b912127ca147c892948d14e2216447287f72b7251748978ecf0af21ac401a81ef025604a404786e10bea1f4215dc4d930690ac60c18014855b21fc00a4179821e05e2037c06f20c241641ec905c852b3e5c00a42778f3a28d4a2b8ad5068609c674c836906da37148248dae84db0d14191837101ba21643fb88e51d9e273ca2e809f1cd230a2099c51d068a0c8c3a8897906e2215c42c912503221fdc0b98ecf0266023c4dd425189e223944e78abf169509261248d19109e060c59483451d32349a124c187109d05ee68c8d71268a2ce2070d19f02f617042df80e0847f14a4160835b295a0b2c8cf4185802e01aa0bdd16b030a49340bd840d047e0b043fe814a830b49340bd840d047e09240c282511b9612ac6e04185849249340bd840d047e0b040de812704da372c6968dd90dce0ac442388431012216c0358a351bb634b46e5948716a6061452a8d6e84db0924926817b081a08fc16081bd024e09b43318f410d2e1f3c4278005091a1e8c373876105620c8c21c426d84920b0445e814a84a30b043cd8079289a460cc0f93ce849349340bd840d047e0b040de812704920b040c1814a84931f3c4278271096d05ee92682c100f255f4ab48e8f029651344b1815f0202533c0c18405002e0054035838f0d260c5ca23817b056508fe92682c107a6258c04a423d84b60d5413b423b926622b2101c6e5069a1d4c1299121107e52444248779055a22cc0f593fa83f70cc422541f98d3a17d43778e5283a319dc5688004839f1e7c006419b8a120ae402f417f8f5a25720bac5c90b962d546db80231bc1057628f8a7082b7055453841039e36227c347819f0205050e19790c881830c9c190870a800b005406080050ad201ac0a184fb19021e6425587dc828720dc3b580f70f32146c37896d505e226a2060c005002a06042b4400580d6050c0028015106e030437d95d909f6582c34740c1802a20dc060815d002a0d2c28f9553101223ec0ad86dd0dca228c171874a82b71dfc3248696818300540ad82e301820576aec84fa81830054060415b802a20dc3478331025a5a4caf088ad09f6554c4028843120a1b9445185e5306e14ca0a9c6f7268a1bf20a1c00500d61e8c3d787b5027713ec060c837268a228a035c9ab018201ac09d85a081ab0d2c42481eb2dbd030610880d5018104361ad852927c21e3432486dd1501035619889ab00d616840fd82e303021db41a5832f01aa200caa98f190a1e27643d340d59356142447287630fee3b3c03585a106961d449a38251103e080c98586d2818326c43d3800501ee1db2035c0c1042201ac0e8875a80d703543b6810d0a1e147c0008631069e03044d5821114ca01aa086c9ab01821424000863101aa1db410881f90afe27644ca87a681ab035408695fd03f5043606a810d29e207ea086c75b0182043410840d58a1e03040c0875b033626aa060c0c102a61db2060c9ab01aa1d6c12d80c102ba07e42bf95590f4e05d4318837f0da614540ad8143068e34c4287414381aa1d6c4d5815d03f215fc12d80c12ab21e9c0ba863106fe1b4c28a815b028634c412d80c12ab21e9c287851b04761df20bac0d50eb6096c0608343028605d436e870102fe143a0bac0d50eb60d0c114835f1356142400a80c11ce2465c09f94ef287a22342dd86af0b3661b20a1c9ab11ea44840a1415381aa00120a1d34707520cdc36940d5802a03540a1879f02a615fa0a1c0d500ae00540a9890b0afd035628789ab030226cc3b6406b93561d4400a80c104220ca406a876d02860d5402b81530c6215fcb54834f136a1fd4287806b224a448428f870702ea2e2c16a4143935608440e7875a81ab08440c0875b13565aa475e87f70a1e216421e8a4701aa18c2060c23d0eb6030428789ab0286))))) (q (q (q (ReplayFast.packedGroup 6 0xac31b823f09a64dfc1308755053e0a441e2802501fa114c127429f81d609c6000824d012d085e136801526fe08fc31b87a9042e15540928271078a0a42138c001049a03bc04b424da11a27b42f34217802a00a431b87970f521d9c10b937f0676006c13882771ce60a7c00080ef01d6093214fc3c3052303bc203427184e203bca95427f8cbe364a13bd7252e3e1754166871a84e33e2400080ef01d6025c219908d2e4a157a136cea9002909461e195b70b5e02ca127c0150c6e4dfc3d4892f081d093604b88e1211a116a11fc029047e18dc1da42498cfa42ca11fc33b002a00a4989897a846b003c009893e821b19dc006835b002e0cc44c88999070a1dbc41e834b025a04349d0861d2ade06fc762903b02964f8429486490f1a1b744828841108a1fdc4168ecf046a027c0f591ce821b005c1ad899113321b2c672876f107a04b41ad861d2ade06fc0868c1684032b0434141dd933200320e1d06b246a0c620ddd6b3115906e627a85090a0e1d7c44f41b183861bf20cbcb6d0a2a2bd20bec4b30956362a0bdc523036104f6315813d031505d6174816b823e191c48d8179203904f608b9766825725ac32e41298f5a5482073c18301ee039c97040f585be175c14d40838106000204ac40d012a0002073c183002e01ac26080e70306005c1d7806a81cf060c00b806b01ce179407a8089103650fa07ac183002e01ac09c81dc81cf060c0b140dd937e3ecc2128fb48167102436f80008143147c32793e70f1623e44168a9e812326048ca407590461fdc0b54001812200043b080a11aea03746b580b30c0a0bf41838a9319061e744eb8ad50e9e1bfc6b480e71ae60cbcae687ff11de1984a2b8a991ade27ec6b3915d00ea27d4008960f028e336460c86af2e4a456414e40dd8122000406e40e7812200043b080a11aea1e5c6b480e719b203d40f882c681cf024400080e71ace1d8428680a11aea1e5c3db86c711524edc19c8365058e45bc64184a91ad61c446b7801104fe306207ac091000202846ba8a63095209248dd8d6a81cf02440008761014235d43cb945681bb12ac6b440a1812200043b080a103062ce2050c0a101ba0b1a050c001012235a428f80a10492039c5608d7281cf000404881f10ec103760b6809100020284391817a81430284059c2c70002024425f8d688143000404880a116721d840598d730f524edc89487f5224a59fc09389191ad61c1c77540b3800202440508b3906a6147c3b080dd1ade1ecc0598d6b0e0e3bac0938abb1ad10376000809116720d4c3b0893b085a359a059c0910002249c6b440a1812200040c187608003061c059800101ce200c0508999030209243c9955301b90286059845f01ea5acc16380a1102e0922050c00108be03d43a896a90fea5acc163810f0ad6181c3fc883901421424496866681430c9c8ee8ad1066609241298197033a028410f8a3903d64d0c22440f5802a14ca073c0010fee03d422f810f2d526064299850701cd03d605980010cee0cc44cc800501ea4e3416340f5800202cc4cc824903021e4c9a280dc816700043da87a30f5e0b1c25b85332d66117c05987f711ca56e489781050d5e2974124934501e902ce00087af0a661ed416396b308be1e8c25b80b301eb06043c940b3a68a02ca000c0150a6603d409484b90f26000412480150a661e7c25b851f158220ba094c4b90f260004124834b025a0054299806b096a04a425b819b268a147c22482c725ba0d5c4c8845e825312e43c9800104920d2c00a853306b604a412787cf124e20ba094c35b002a14cc16396b308be0cc41c2800109721e4c124812d025248940e5823f05b2199c2f78536825315c42f7906480030054299850909721e4c03584b5000211241a7819b096e04a48dd87cf30563c64268845e825301ac25a84b90f26005429980010892066c25b879f01eb0b1caf7882e81cf608425740ddabb212da059c41304910246059813d01ce1ff406e817d0122273c4778861232a39d4582409182fa14240ba80b301ce1ff406e8129192216445148b4b232a4e44772888d01ea09b442c86070d5e14740488cb91b6253e46748535035a1964095417d81ce03743fe81bb059105d6190817506860dc442c87f702522afcae68dc482eb039c3fe80dd02522c140be8c988257039c33b827081cf04ac06e81290166039c06e812915aa31c4190940f02523a646de94e9058102ce06e80b302e904ae06e80b3025605d664d82011b8d04ae095813d946a04a2095c13d22860b1c09582c901ba04a476a83711856324c42c8a23157e36ba09ec13d02520c8406e80b303ce05d46e38daf1b8a324c3d08c0b239105d674c812b868604aa09ec2c701ba325c6ed83431daa3702095c0dd02520d140c18b048017002c19e40e784ee325a06ec13d02ea04ac07381b901ba3394094813d0a4a1e5c6978db8837304a40ba813d1e82149469785dc82eb039c669812a827b02cc07383452655039e05980e712ae04a2073c1291e82039c5a9813d146a2d5a09ec251025104ae09580b302520da409e8c3516b207cc1a280310372378c9bf833b0bc237746dd824d12ee027cc0a8bb70bde05d459990ae849b02cc09493b7121a33c20dcc345016606e47568cf083730cdc609413d82521e1c09e93a1186504f60948f41027a4e84617413d8256) (q (ReplayFast.packedGroup 6 0x2d6a192c0d928b2515432496f8862347ec188425786564fba12ac0150b4e001205ec32504aa095c05e40759dca0dc4446860710b21abc4aa807487bf005415788ad1df63c6a11fc23f2b110f76261851509f90ae600b80150fba1b3c40587db0a120ae21ecd35f1192130c02f86e287af1e5428b913509890f56918839087a747dc4fd43bf8b0e42320b8c6a102e10ef67de848b1f290aae29182aa87770cdc11143b987a6173a1d7c3d308d90e861e983a0873b0f4c1ce439f87a60e7a1d5c3d309910e4e1e983be87230f4c1de438f87a60ee21c4c3d307750dfe1e9846a80030fc4000437d87de00021b6c4c700010d961fb800086a30f74000434d87ae00021a5c3fb00010d261fa8000867b171c000433b864e5a6a18dc337210d070e1f181c2847b0b7411e431980b2263a0a6c7810299073eaec81ce84131a1c10440bf8b6a02fa18bc5610a690c4e24a847886171ec400a43058306005a17cc2612f990bd69db801485e30d443de42c18692151215fcb751b2a313c71d8393057d056e28f850902b63b4215fcc4f109a37d213bc77723fd07165b980591a9607146c9405984ee277456a879d00b2276437f8a9928ae0b0415f922522ba4c4c99382bb205a40a490c82e987d2000215fc2c10d9209dc302940f0f3a515c19f8059057e084448685dc858309dc56a879d00b2276437f82e50e8d0afe13b86050dfe1e74a2b833f0a521abc29e82bb09ea48644468001057e119486b42bf897a37b214fc77b1d5a15a213bc27713b20622142c0ed124509de00b912d00d509be2a6806a83d30cbc3a8894b113501660f489d900b206220f4c6ff0f3a07a44ee8ad50a52133429e41e98dfe1e7417c8605060e0bf454795b303d2042c2d785eb0d9a2aca0f4c1e90e8507160e2822904dd07160e2806b0f3a32b42558cb7097a0aec5108000838b09dc035879d054214947ce8321025a0d2c2a291c9037e1b7442b8ec7038a20a44198649294509de03582a102da2f2c2558bd5097a1bfc54c800108ea23fa137c34b04de3a64656426f955201aa132c4bd0001098e96d85d105a60bfc8f742518f520052101c6a7002a15a410184bf1015080e3b7879f0219054e197850902a61dbc3c185170ef6226410188e282a7054c126c4e92d661bda0a9c51f02a620f4b59885e82a733bc0a9423f8b623c7210bc6b5062506be0c1818482fb11dc2bd40558cf2015413140978926125c159406f9ece3da433e8f6a80ab19e433e867f21c1006e009801b0115013e226815502ae3d2a01ec03d02aa05647ac4045830e005201ecfef02ae3d3a014c015007a02c49bf80290e460114110863700aa010c028804e80ab005401e818700521c8c02a804700de0bb48a3406f807a02c400a937f00521c8c022822106760874291826100de5ab202ac015067600f4058937f030e00a43918045044224a4291826100aa022410b82ed0a7e01be3b3853c808b01140d78053009f08fc04b4029867600f403780150306148c0c3937f009e00a40d5804500a6075c0be8097800217bc04b417daa5633fc6c58b6b1cb63842014c33b007a01bc0278029002a02c40c1818726fe08741848a27018a05f211fc40f2a5e17a210bc0010bde09ba0bece1f1c4e362c4e3802316d501be0588483229607ccb68943e809f005429181d7007a01bc0278029118a06ac00a80b10306061c4e382ed0222404c80a84271f1903160f8801480df005419d803d016208741848a270442181c01481830a46061c9bf825103ae271c6d18b45191a36ac037838d0862147c1858465000101be0be8d94807b0054291818709a600a49bf826106761d5411f8217302a060c16080f100de012c29e8a3503ae09dc12687731ce60a14b928265018a1b7438d82bf24160bb44b8801d2d5a041401e829f138e0ba412889eb19190ba670884ad1b150a7e00a937f0052061c10b8183058203c451a852303ae098429e823f00de0cec13b824d0ee60a14269804b1ce65c9436e80c504ca605438d82bf003a1d5490582ed2d5a041401e84bf096638546c28de500462d92128c9e91d3100f614f82510fea448425f803c850b54741e0957684ef153c1e1892f0809031600a852303ae28d4130853d042e0b04078806f09a6012c04380290306605411f818726fe0cec3aa824d0ee618dc0628e73125e13ccb9284050e36113c4b881d904ee0f9c1248be117aa2f8c7798ba884ef5c9438d8265042a086413b833f020a092414f82511d321fd45a1856d1b4d0926857824921590936c0a833b0eaa1d9c11080ab0a82164c95e86c71cbd01be16080150a460984037824d0a7901be0008217058203c411f8285247a01b4038806f02aa0e22142c2170582022c07840c5a36a0314038847700490316142857b01890b0600a852303ae03b411f82c1059b103c04b800085830b042d980ed047e0b2e20382c990ce0002163c4b100010b0610b9249002a03b42aa9815047e4dfc130833b0eaa43a42f3847708a6101a14fcd891c1e388c7798e1e85232d0c0978d9284a317742f98da30966364a127c4292995085e0758216849b00543d4937f04c22f0c1264217802a098419d821722de1ea44bd823f26fe03bc12782512336103a138c4bf168909b625584bf1b29093e00a87a926fe098400082711786025a10bc0ef04da00543d482170c0e) (ReplayFast.packedGroup 6 0xe4c83f887310ee45b444a92510dea41f434d873f24bd00ce022809920e6073483b924d20d216b40468f5b00ba044c838803300020a8418e82c5072641fc439887722da2254942839e808b02347ad811320e2000401981cd20ee464c243832508fa41f439f828f0fb201143234099811a3d6c0899071159a3ad403d907502b23fc483780491f32109c0ed404981f2012456d8025013209f4149926a83b702347ad811320e2000483780e120d205647f8907500f600cc0ed919305420b141d7907f1112221c2d5916d11a20e741cf84ab2509076e0468f5b022641c4a958000839b044c2e2808d0599044e0468f5b02b24a847f8408d863e0ce41d4840307fe41dc839859f20de02341508113039a076c81980e1058a41a483f8069072621dc44a98530d3a47b483e41db839a044c18f83a907fe41cc20190770b3e41d48c2815510f23fc445b8e6b20fa15cc91183b90b1a19fc83c41cd82260234837831f0752100c83b872b0e5241f483f8e6b058a4bda089c42102260c7c1d48421011a0a8483783ff20e6100c83b859f20ea2b3475a903300ce46140aa830510f63fc440a92b103b641a40e68229118e0c7c1d4840320ee0ffc83a867f20f24204a2584a10c51044e837831f07520ffc839840320ee167c19c907501c241a403482f30725042644583ae811b41bc18f83a907fe41cc20190770b3e011c19c9075159a3ad41f18ff102aa40cc03680e1071e41a443a887710f6063c034888b11220fa41d584810212044c83e87d526260234210802502020dfc33b867f20f24204159873d07061d9c29c87c487d341bc1f2c723258642021f1d06f063e0ea41ff83e321020e0c17592b30c510f8e95083a9875241c21c7c339071e0c7a192c32507550ea619c9075063e18a407680ef1f9a3e6421383a9078241ca1d4c06305e60e2219cc4870c510c96447839c863b1224245831d20fd0c7e18f907306a241d218fd07505d20d248388e5920ed0c761629032860b4b44463430380ae0bf6073818885e747641d74293857a09f2143d5ef000d08e619082390bba1b6c1498c3d1e822fac1a1828706dd0a4e1a38e99186d08e611c828790b21fdcae88c3684735f941828af284632f945e8892717ad084e0df80831ea108163a28437155d065e81d904704623f2a081c25b066e60540f98483254a0d7400e821c81b7040c37d40918cba1a149a286a48117024414c40758f6a0b8c2478ad1132208e4183950b030e01d40459297015646dc07780da811718840458265000d01d63da899105c60c1ca8581970c4201d4045c5e505b501d617187b513220ccc184936515a2065c0c381d1067e0c1c34882392272084c41a851f011601d41028105043a60b414988eb0c3e1d1a045c7b51322188417183072a16022a109c2e30f6a2644199830915a2065c310818703a20c1ca85833f0d2208e4109808b81da24c40458071050e0b6e3a6874b02e21a5a143c68708b5084e9b2812d227201d40828205043a0a4c3a3861f09ae60b2102d44f13aa45e416641978f6a4d3c05591b70b3a050e85682e9215104a6ad98bf281b71e0c45986a701063d7a048d60729a901d614c804f0d8a052c30f95b5044900ee3da8e7f227646dc2fd81710f71001e40581430122001c5b580751636202c0c3811f167a043c5088b6d0f2e4042003c80b15aa2cac01d8b3d000e2bd403a8a571635001e03a8b1b101600a45b6850901b6061c59e812915aa001c595412980522db403a8b1b2d662daa06dcb6f0252202a03ac80b15c6036c29280750f2e0ce448889f916123344595407580162da403a8af516da00ec5528b3c81b7202c0a1809196de002c10940758016202c014807516124e840c38b6f07c62cf203ac80b00522db419787510a120cdc571826900162da448f803b167a0fa41a18b6f23922234772885710b2217430386110c1e182441487f710322d6c05a9831012256e41118ab5033a0bac08381eb16d6036c15088490d6210ba005c80b00162dbc03a8af502530fa40a1407580162dbc4058187167a01d40948b5a8077061c405400b9016002c57a803b0287061c59e400b90161e840a1800b2171050e4058187167a3d04584834326fe0f945b6400b90163d045848ae30f4214940058ad500b251c45958f9d16ca06fc098903a8017202c9bf8b6d030e2cf47a08b090686142400582ea80eb00ec5808b6e8077202c3d08f4116120d0c0a1807514c220ac5ad89c305b6548431782f316360bf44de809f007501d60a1880b1e822c240ff8b6d032e2d6c5b592f110b21fdcadc8107020a0d0c2848ee52fea081442e8819063e07b43a883a9109220a4306888d0d6215e47f98b1b06d207fc48f8ae300ea036c175887d054220720a1c80b1e822c241568b6d14460c745ad41299016148c285814302521eb414396eb060603ac2b2421387d22bd41a3880b07c658843aa850d109a215c42e8b5b22421f5c1098b6b05ea09442708b1a84271054405852316d21dd41098b650502442c40894550c0e0fb419e8681064a193c58443ed83a629bc78b928907d703b4b8c43e98052050e5b6814315ea065c5ad834710163a44b10414387c6202c0a1850b016a18cc962414396da14241a38b5b12ee3b94214842b0286231485e43e396d20f8c5b643e59d5a2c6a1f1c323068e202c1b890491d22))) (q (ReplayFast.packedGroup 6 0x4443f44017802e0a0c03541f18ad6043c38541eda6ee5b1c34c41af913e5acc44e406f8fd2060c00381af041a01bc6c741af8fd2060c00381af1b0a07c46c7842d1b1a08cc0f641f18fd2060c03741af8fd2060c0d7806f80de515a0d7c7e90a164b14303802b0306001c6c78353085a10c46c68917006207c46c481af1b16321419e8242841b1fa42168d8d0eaa1054285852301d649cc324921b025e3614140820c8467001c1a987e90f5258146c541eda8ae1fa20efc09f287d06ee46282210b1a4b3a037c32506721fcc0378c850fd21e5c6c685250eae001c05a8a7d078e1054909981505662afc401913505a23612037c339190a1fa43d08d890f2e36343ce8c1d113606ec9af81ed11c6027c05488291aee4b148c592131cde480425394590946496c05d806f0466077c5d143398fd21e5c6c693a11a62307428a8d76864b14ec3f4431f86960d247b3431d9ed20d948664311a4660c4218cc3191e520d2c731431986ca0d24733431786a624ea18ac51f19dd0b6e7cd82da81ab03543fa430b8dc602a43c442fb83021b8a179c8830c3a13149a288b2856b1acc44184d5098a0604b0588b285631e0c492877a830b01a41ea4125824a0ba41be90cc824b42f41a490be801306140c0800905621d7415a829f01ce09740048179056214243ae8e9b2b7213543fb87ff10b223bc09292f105f500260c082b10eba0bcc16f8009060b1fa4af7875885e70ac43ae818101ce0bcc004891c85fb03c405987e1049d0bce1af890685630ac40c0876b0fba0a7c21a84fa85e30d4c49342d584ca0b1c44b429fabb20a0c0c442938cba12fc341428f84ca201a141cee30f3632040b1427da5de243a137d0cf05d2430212cc43f0419093e349805500d5000687580011ee10906132836d1c3d08e611c8c1a846f2cfc0968d1c840f399470a41cb9d32001a0e0d2e7055d06be909831482bb0364a2c415b8956363a06ec9bf049e0372049c2af0126308c30983b70bb904fe09f910706ca3dea09fc2e900023e0a09cc1391c520c840ae413989ea2a5caa240d79c4e035c71241339b12388471180d78642056a051d219058a3b82004c189024a00241b3832106be03dc07380a31e3613ec3cc88ad07be209c97881ed113e228c42b980705be192417840a381ce09641af8207027204fc28480d707360f741af8207027e04e428480d701ce03dc134850906420dc444680a310ae21642bc81910fee573409986db0fa6182c41386e927f904ce190837110b21fdcae688570322142444685790a2a18340f687c91092209c9fe869f0dd9035e06b80f70a5e601c36a881124ae03c41ff8a25088d04960c4835f01ee04cc269820701ae04fc09c86bf024a03c4025893105be072a099c009035e13ec37d8347026608da0d7c35f0012134c073820701ae096409f81390d7e049425289b7044104ce0a781ae81830cdc4ac400985fa002204dd4e52fc9002650980c1013604cc004850903823a6c004877b0e1e249c38f41c18eba0c62099c5090eba1dc418c81c081830304120809b0266083e38596b30eb104ce060824102665aa4b5987f70c3a216452341338182090404d84d50dfa0d0c76a871e818301ac00b806b013603043ae820f02661dc4004829e826714240e08aa502661e44087870e838318b438589950f8d030606080150ed5030604d80c100120dbc42b9125002a083c13e8568813709bc0c4809b0382058a13ec8ad226a1e6212fca071159083e02c866883b70e0c16a40ab802e00540e7832f11d619dc05587830132001c08895cd274a15ac3fb876f0c0e184430988590f121b8c52a80b5254a1dc435388b32a9a0b8ca6f40ab825a02ac0888806815704b400b8015039e23ac33b80990ad6184c37586070c22214405a80ab306253cc35788d3066e4a940d68223110607dc0cd88350a520c5c4618c9c839f15a40968836813300540bc80991236047c3239031039e0e0c0b54099802a05e403581db041e1bec42f92ff0fea005c892877b0132554c38780591229083e0bc801503b65c5441b8327095657343cc87f500b2449427d95530a61076e03587dd100e1c7c284856b04a60cec30386110c26067441098310d9d073e15a81cf0fba201c38f83411d59073e0e78f3710bd073e15188370682267a0e6c79f06b626440e741bb83da22c20cfc19f006505f6290912522565182072c0e5023605f44a741718bca39fc3d9913b0e96303c7cd817082ef097c36284ce8227567c7e740998ef6521c42f408d98120c2a024c61d03761352022c04506ca0ba47b140459ece000485e403380661c8c0468f5b02b23fc48378049008a41fa024c033011a3d6c0ab903320de0b141f240458e4e4204951907c806702347ad803302ae40ca019c08d1eb605647f8906f009201140194049811a3d6c04c9073022641c40e69077090e122483f85b10e720a0c83e925110d6233418e871d0d366154134820e808b026483981cd20ee493483485ad011a3d6c02e811320e200041c9887322da494491f907c806702347ad809920e6073483b924d20d216b407c805d022641c40008acd1d6a01247cc8033085641e42c18045028e464c0bb84871f9a0e4c439887522da1fb492892f320fa41ec39f8724808b026483981cd20ee493483485ad011a3d6c02e811320e20004150831d058a) (q (ReplayFast.packedGroup 6 0x140358009002a1a3c353865d2d661ae41988135012202ac0a78a0b0b0a160cb3580a51371053e32e86a5000a00248e6823f2caa1aec0a58aa2828b029c0028009002a42e4787837b0f761624acc823f0a520514475814b207d05160028009026a0b5c3bb96c6814f00141c18377014e57142c491cd2b1205140ee8128828b00142c485e90ab6473400a852b22a603ac03a8ffd088e2374871412980120bcc002806b213a4394327820a814f0ddc1c18005001202dc16e86a7012256242c18589014e438a05bc383000a0032053c0150d1e001403586110c2619bcc1886a88107001400a823a80eb001400a9640800b005caec800480934b74677834f1105001602487b50cee002400a80a70d2a1a5c2ae86070bbe1764094814f010656cc03a82e3066226444cc802703160c1c19f80050bfa0cbc28484cf0d5e568c4808cf70616200ca9c97d8810701243da80a70aba0514041814f001202dc0e88ad102a60bdc3bd415385ee1bdc42f851f158206c205bc14f037200540bb80b7115a131426a8353033d02de02487b5014e1a5c2ef81b5028a05dc0a780b7001223640a984c30e66067e28f92dc82a702dc00488d9033e1bdc28f81793059053e02487b5014e1a5c0dc8129024e165c99f8677000a051434a86070012053c3c188b3037e054c3bd83290a12043c32081b082ef00243bd814500921ed405386970bbe06d40cf82fa82a70124171908e829f049c09680490252165c3da80a70aba0a3a0a2c129009200243538145024e04b42cb86a4828b1a1400486a70a3e0d4c00a868f028a080435241458092002435380150d1e1ed44cc92dd0d7104a602487b5014e157416380490f6a1a5c2ef855d0372002435d8655025223ac0a5933f11aa084c076819682531aec02487b515a226640da80db8fa6067c38740a7809206e433b80090c92036c094800511d6051417180a7056a23640a9814f0f9a1c3cb0588d4829f002428d814f0f064b7442f414f837e053a0a9c0090a2e1bdc26b92dc829f47ccb2340a780121a9c35286850c46029c35d41458092036c09487b5028a01d41988991060e053c2ef868702ee2fca0a7c049035e08120a2c0490f6a06e409493890cee00140f3814506660e14184828d03e21a620a2c677025200140f381b9271219240f682668253012406d87b5037200241aa8ad105c22664094924304ee05142f289cd228d05160dc8009002a099c34786a70d761acc35c8509132904a61aa838b05c204a438287b5133244f4c1982cf0242013a094c2ff0bf2467416940db8372012406d835507160b8438382ff0bf20b4c0a2913c81b7192402487b502521a1c06d8657029e0b8c0d7874481b704a42fd80490f6a005406d807505c6264432294470b1e4ae206dc1290c92054c9e580da83e30f9cb6796a282a70124094861f0d0e1ed43a18677000a0cbc28481290c0e054a094c64900921ed434c85df0bb204a40f6833323de0c3c184860309da0e1424280270e7e1ab20f6d32f01b504a602487b50d32177c094414f8a22053c06dc677000a06e40f380db05f6130c375960b0e65036e0cf84d510be0c3406d41e780121a9c3528685062a1ae20dcc30309dd06c60048807000e1f6cb05871e82db00240b641af958a01220a9c6af0eca238c476912506ea5aa406dc0090dee217caa9877a815b00540f882ae80930a7c056804909d219dc06d8004815b012433b8005001206bc28f8049002e19dc002800902a609a405688a5107a554c0968ac11006202490d88e511f644bca2e81f926a105a632986511a9902b633b8005268a57bc403404980120054056829f002e01240b4856909f6186c4b94169802e012416e833104b600249a38169082606be143876e82d30a7c27480dbabde1f6a024c29f0012005400b80570092236405681690362036c00a81af2d6609d436541b182d2005414f824502d2002400a81b10ad21dbc35b864702f2047c80741b182c605a400a85271236005488e81790fea53cc2a14169802a06c437d40b7802a1bec347819f12e502b614f80b703ce02b400a81b9247a24e416e835504b60cdc11e8169248e5a0c9b986d129d607642b141b985ba0d5412d8337037102b60c080ac83cf060400a8057060a0aba0dcca5d1ff24e2ca75856329de2b4a0b4d1bf05ba0d5412d833714ba07ec7fc961729d6159c2b14115a3f6155a05bc20f0012005402b804911b20d9c05b824d09f502de00a8333016e191c08a40b78c6602d40f39365016e2a1c3ef8163023e3e2208ac0150012258402b80490372045437d86fd0e5a43e438791fb045e19249ac93e5017623d4a7c84a502d207b2117c0150012258402b822f02d30e0c197856d0fea238c0b48763013e554430396bb299508be34a86970c0e0894a2e85b31fa6238a08ac355064e4d543fa9125224251849f280bb045e192422d811507064bbc4be420f8302005410782ae841b0c8c1a3836f2cba216426592a683030da400b416d8ef60a8c003413d882a149c09e4143882a002478180f72096149c140910b028d03de00488eb1571037e1f383b10285005e0c480098302005c073825d02da037c2318009002e039c12e816d01be03dc74c880681ef4bd407b8e99112d037e004884b0a324bd406f416d801205b412a832f002e039c12e88f511fa1fdc43095b906de) (ReplayFast.packedGroup 6 0xc00480790311010603a804100fe000c06c80f1000a002400a830303120d5c0c583f9070218fcb2f96492426137407d809880ff0124001830312ea1924077807e808301d40208003030200140568057013101060018049001a001403580550c9201fc13d802b01b200240c4804101de0d5c19892c5088e137446f807109464b5c5df859529b101fe0048015287e027c0c48eb100ae15a40e7807e80eb00140248075002a028432182e321610286006800500d6005432180550c920124001807500ae00140358009002a0504055810f0ad602462b4807fa43613ea03cc3570706062a03ac015000a190c3e090e28093000c0068005002a19cc6988643049d000e00a800304be005c001800d000a01ac00a8075009201fc451404980060024024876f097e001a024c049000a01ac44d88e3105201d49af81a103460634309832b002e00341a781e9278215ac325864d020a02f403c807f8b92214c9f14079833a005c001896b03f620f203ac2930007005c024800500d6002400a8075116622b43098079098a0cb4002806b0c26000a03cc015115a0d6c3cf89911d96135203ac1cd00920cac002806b0012005403a85690a2e184c284935f06c615ac0ce8783020a043c0fd877a80eb0124195800500d601d4309856b02220ae203ac00500d600540a784fb014e0d54170812f01421c1c3cc4049916a0024371834f1192005478d800500d6017c26180090dc6005478d804910063c643e980590d9657bc3674049802a086c78d40198ef65c54003400d809216d40028017003201d402b81d929de01e4090800d0b6a53bcc19804e80f3266439a8ad280eb006400b80490b6a4cfc943926506ae01e403a89910e6a12840484075809216d493280790392006400b800502420034027c741009d00660248005002a01d43dd8019267e4e8403f80490b6a00649328079250e005c002801500ea1eec2f48587210a00241c190b111ba459c93788eb230d01fe02485b5003252f499f8017000a005403a919b017e4d24187830107060a5c0ba4019800a005403a87bb009216d42f780bf002e002402b8135302e076497794ef021200cc03f80192482036c09791868033003c00c8785150e1b5405c4109809216d400b805729de001400a80750f760d6c84280bf0666087c1878109029a076a084c005002a01d43dd924102c501d602485b5000a421405f801700ea0ccc10f81f3267e04d40064075800a01242da85e90b0e15bc84285ef017e005401990e3218a237401f8421073e435c036c10910d1012600b812b000a051403a804901da272c1998193025603bc002806b033e088410e8309070a1e7c39d9289063601b415a80ab032d067e03a804901da272c199819302560204002806b126e067c187830913221e7c39d814f0532041405587f0833f01247a2807501da272c19980ef044606bc1c2835b033d06be03a804901de0ccc1118f4501da272c095879f033f4a2422d4193825601240778075002e0cccb87835505c21cd496d9197126e0872095c075009203bc92480ed000a276a03ac12b0092067c9968005001200542f780750802100c04381b5029645fc8be8033032606bc3dd835b0a5256642c2809906620a720dac049033e00142f78403080201d4095806b002a06d446e80ab208906d691c9167093a058a0d7d0c5213a438c86b85992195064e0028953032504ae024819f265a00140d785ef0802005c0028015143e00cc09584b301b6128438981b681b7036c35d41af800a067c0d780150f7601242f784010112058c294871321ba126c06691b4835f06bc00b419f802e610c0cf87410e761e7c76e8edb00924cb404081b900ae4b6c16b89f7024e029c17b81b483730124002806b00da02ac81f406d800a0024036917d053602620cfc005002e42e40a2c2e105c60262086c1530d1d03eea6c829b01f6519a048c009029623ac07b8741207d012600b800500d6005404881450092015c055819f021a05dc27d410d812205140248057000a01ac055819f021a0024b6b883503160e0c39d838101aa1bdc50684c30c2615ac082883b0532013c4f1824681ab0cbc3a8825301aa5aa2086c723000a01ac00480150ad2145c3cf810d0d4d067e0028009002a067c0dc86e30666454c4e5801f01d610620dcc009002a15a4002806b0c26077c758419f9712486a024c0910092280417081af0e6a0b5c09380a7033e2b240da8145021e15ac3038263265d06d6002806b00121dec37b828909a9029e002806b00120054053856883631f94b8a84d4835f00140ee4049812201240bbc0590f3e03da024c091028a00140358009029e062c1c187350092067c0ce83d902ed067e78781528093053c002806b0156067c024819d1e1e079a0cfc14f00124c2c401819f116659fc262419f800a053c985880311ea01ac0049147020a15ac303861103360fcc3c484cd016a4b120cdc00911b205cc0b7967f0a2602ec4ff84fc80931424002806b001202ac158819b0a3e0a2402484d4833720d449286f682a7001403580090d4e1b0c0a986b2831700144c8800c828b0ddc0a241779166131444188b5235e554a0a9c19b0d09053e002806b001200542b481cf014f13ec14488ac8123029c048814586f642e209dc009002a04ec2b44091828a029c04840a58c0e17fc0158ffa8123)))) (q (q (ReplayFast.packedGroup 6 0x362a0cdc05f088e111434684e300e9044e0768112833347c4bf0417da2424f94324817c832f162c16d400180020ba41b28f6e8327064c1a882e92175064e863834d2179062e21585dc800725b400141898d7a000a0c3c207000505c60b88002807700ec001418387a6000a0bec17d00050396072800283030aac00141138226000a0bfc4f7000505ee0bd800282f30afc0014177a036000a0bac871000505be7e7800282db08d4001416b8576000a0b1c17f000505768ef800282a73bac001411b8236000a0a7ca7d0005042e0858002829b075c00141459556000a0a1c1c7000505061b5800282771e1c0014135a276000a095cf85000504a656b800282432afc001410f93f6000a086c94f00050426479800281f73cf400140f99cfe000a07bcf3b0005036e4ce800281ab39dc00140d195aa000a065d46b000503067328002817f28d400140bda8b2000a05ccf23000502dea2b8002815b515400140aba7ae000a053d38f000502968fb800281431484001409d8a46000a04cc7ad000502463d08002810b149400140838f2e000a03fc7b3000501e63ce800280eb14f4001406b8a76000a02fc50b0005015e04280291c65012600185230af61bcc2ac404181de0b32015c15d000500860c38002803f060c00140198782101200bcb3b0c222d0a00ac5830fcd00368b283a080134a3c0014005a31a000e00c8017001a000c0028009002a00842b4877b003e5a3c49a4021802e006402b835700420034001801500561bec27d88372ae6094c0de96508057005c00c805706ae008400680032d7a1bdc06a88348033003400a8019036222b200cc019001200542b4800500d6008427d93e711ea1fdc00685430df50066015800d00120062015c021001a000c0ff800500d600ac010800500d65aa4b8a87f522424f9c3ed402b8e6e017c37b4021808200ac02c800300422fdc0068009002a15a415786fb1cb61e62020c003004200ac5fb800d001201040b687708083010401580590092396c15188968093000c010802b17ee016448e404180560164001802117ee00343858ad90e1d00ae0068015023e191c48d8179201d00860068005002a00ac02082e700410106006802b002a05ac00680b6805705dc00b400d802e01d4020800d00560b741aa92fb143e55b49778094805701fc020800500d602ac0a7804900f200aca2e914f013901260248041000a01ac00480151006202447288fb143624d432d93e709f900ae020807f029e001403580ab00ea0124001801500f200ac758856b013e041404180c906ee0e0c5259066810701fc020800500d602ac03a954d012259fc105903a80f301240208003000a01ac0048607010618440cd878880eb01fc0208003001a049c053815301324c2c47a8803013a01d49e7827900f101d6024807500060cdc002801504b64374060968912fd0276002806b00120fccb3f83d680f3000c03c81ab000a049c02080a702a60034004814b279e5a8c076860105b1026603f804100920034002806b002a0b8c16e9463070604a42ba89868123002445986a729be1e0a03fc07f024e0024002806b0006080c0248041001a005404893cf01320e0c1248781013a5a8c359868f0cde0d3c985861110063ac4541816e813b03b4004922505b223fc0a54099801201fc048814b0a5248941ad80490006003400280150f1a126404a80ef2b360b6407c8405110a1654064409180fe0d6c0048041001a266416e809124821ddc127825b0092000c19b8005002a181c052802b0c7a00744b440918f0a1e0450b407f86b60104006807f01d603bc048899905ba4bec50f878125de0bf203fc00500d601fc16e83830156412a03fc003302a0d6c002806b00f206ac04c801d04b601fa04cc00300f206b41ad8337044607dc1138091800a01ac03fc0ab230d01e60248003066e001400a8221125225a48f04049802e010400a807914f2043403c807f008201241a783530989012603c82e3082a000c006809108e60b5429395b30c4e0f2cac984591f260122048c07900fe0b8c00180b500822a1c0488099029e029c093823c8133135c0208003000a01ac98588f510063c643ca939f0ca9024600683eb1e2d01fe171804100060034002806b001200542b482031166145c98588d90c9e23d43bc86dd000e0444a7986af0e9101e6002801500fe1eec03c80412a96000c006806b029e02ac0a9853703c2050c8c380f701da06ac90a82d880ff01e4020954b000602d4c0a8337001a14b41ad807f052602441f396a3035a03b446789ff042a52da048c079000614b4149835b0082552c05a9815001a0e0c29b81e101da281410a89fe80ff0d6c006800500d653fc1c1824880f3000c05a981500820cdc006800500d600544cc82dd04b60d543dd950d0a5a285c3c083790c72015203ac4d30005012607696a28083000c19b8005002a010413d80cb0139010600193a1000a005400b8a0d0f7601ac02b80ab06ae07cc02080d12c72412a020c0032742001400a8017141a1eec1ab8057090607cc19b8939178258c494082191311000e006800500d60104303801511ba01543248003060634c400480ab0332184c04840418092010400180d9001201d40788189060604ec1ab832f28ba15ac47181112ad607ac00387db054e201a03ac09f06063ac409d40418082) (q (ReplayFast.packedGroup 6 0x13e000810b0bca005c94587410042192401e832113ce0754858403d81260abc197850928ba2af44768375018d005e00080210bca042c2d7864902860824051803d009e19d400f83c103ee01fc04f808b055e005c1c680b10fea3b3a058d12522423c649f28d98802f0abc00b8eb081174d6c190808b01622c4c5bb8b8511262e32058c32129d225dc6fb408ba6b626ba027c0010042178c02787410e7e1ce40b5808b05ca27cc2bd408b809e1d040b587390e7e16bc0a180010bca028c01e85e305be535494381fc802f005c157407b9c463a646d3404f8b5e050c0518209009e01ec0589055237e3eb203dc1f300fe0002027c1f30b5e050c00085e5014600f4104807f0e761cd407380010bc6022c08f96cb009e0bfc03d81b30af5022e07580b10e761cd40f980010bc60cdc76f8f43048e0c1c04581fc814716bc0a1820900021794085808901de16bc11080df126e037433a409181a6057203fc0f104420eec22a9037080d00f620390fd016206ea01dd5d90122021400580bf00ea136c09586612a4a0514aca833f02960bac81f803b007a12cc68e8d3d1daa353a01ec131025a08dc0038ed516ed00ee4a48a4316e9002e03f800b0bca0d62005c00b00fe46dc2f281970269002e03f80d702d6028c06a86af01ae0b7c03f91b70c0e00ec156800b007a0abc673832f1e1100f600580d500fe46dc35780d705be181c00f8321007a2c9468580bb2fd61424071403d864201fc8db8607003e0ab401e8f09171a0d14089403d9e1238f2005c07f236e035435780d705be03e43248607003e00ec15680f7007a04540058b76822b035c00f82df00fe46dc06a82ad0076181c35780f7007a02ec1a381cb022760ac27a80da81770ab405d8d0881ef0abc284832f0eca238c476912506ea5aa466e89191631035606b82df01f2192403f91b70c0e007c01d816b055a035413586dd0e0e1c1411682c3044a108c00484f517f603dc56381670fea44840898d991bf2314c8368cbc82271de45508e5081ef12ac003812f0a3a0e3407b812925ba340a01dc07f05c246dc09a858b007503de1a982a91231035e03f80d70bca46dc07b858d003103de07c807f236e05dc156812523f9035e04e801f01f6044c156802101f2192406b812501ee0abc08a81299c7a12ac714411586420454aa9813710061fdcae68e12822b049c5bb40f780fe049406b80f90c9246dc3038021055a045410680f7024e2cfa07bc51f026e03da08ac1250042142408a815b1b310456799812501ae04545bc81278956001a092c17100fe17947cd80f9236e00840b5861f01aa3e8c2dc92b705c9045608a8e991c29045603f812d064646dc30382ad2fd6249c40188e50eca1abc06a86dd04620b042778cb281af01fc07c8649236e181c01082ad022a035c6918b371e6604946a889271a8d049603f91da81af083459383530a3e04948929121123205cc4ef80d71a3904963fa92ff1a3504561578b351aca3ccc19081150fea57346a241158a3e4494890891902e6277c06b8d4e82270ab403f91b701f2511c5fe91fd0e42162c06a40f7855e2cfc6c28ac11a3900362c0800d035103d61a2880e81bf088495296c681bb07dc1dd40d7824e1b740a94043831200140a780eb0085029e053928b0529009e20d8026817712ac680408bad06022a056c0a100e9025e04e845680cb037411c405596e612cc5c14047815a046c02683b30aa6153c2a540458b6602dc20a87411d7e498c0ba401b9b5624645a2401381de02b2000c0130002011c2e180ef0251004e000801301e200c40269315076646cc08480bd0aa60c6408d8549087602741e68258802703ac00d807702a21154000809d08a20504022805f015a04a4009803109e65a6404b80fe808b007c010800100ca468c25d96fd00aa090406280590175006e0758001012a161c00d403d868e0e6a00dc3ad000202542c3810d015a02dc1df86870b5e17ec0018027010a01e405f80b92671000ea1f92888003011409281930b66099401e800301da006c0008fde807b00f402240bb84ca04cc003403d86a20ba4092800304ca03b47f085b3007a00047ee4043976602f2001c0450176000c00d812504ca064c2d980012159000e001801b8036519a01ec043244d000e09280030b66064a001c2e90326099405d90a9000300042f792e900b20314010807123421ce43a085eb2386006c06580b7054a054c2a889a5240a051c324826f000e03d404981d517f6279a000c12501be16cc06b800100be000c0bb85ed0c5640e2000c0df01ae03bc000803c81bf049408982c880030d9417480ef1cba0b24000807b247a21547ab4001824a16cc1e8800100be04f40c440038e1203dc07782c901d6239c04e80b7031202f4211800312cd00f609282c90b66000447097df247a00f206bc1250336035c078800125d1035e09280ed059200044c6400b8642279a000c00100fe024406b40018016028403a80df0bbe000439c8153008a007c076801b25b20454acd40018bbe028403a874700021be407692e281bf035c2d980590bda160c54440d782c6035a005c1a102c61cc40a99175014201d426d93b9004205ac35780d70e7e09f409f8163003e099400581271e8a04e406f8ba28343058c39d809101ad067e1578c250a2a35fa06bc36d04ca007c010800b01ae) (ReplayFast.packedGroup 6 0xd4c1a289a0804f001402b4003805a000c0398108800700b40848027003e0524080802d0056025402f80eb082e043400192c4804f0b2c000802d074e009c7d1927b020200961408181004900b616580010096007c0008037004e007c04a80011f4649ec0b5802d0e8209cc01c402d804e0b2c01a9146804f009c035800c804f00fc026802d092a028403980950596161c00085bd022e007c52484f321fa48943868026805b00b4000404d807e0004165804b81e2013487e403f821202541658587000216f408b831300e601b201cc001245a043404b927b006f1ddc87e403580a201fc02d402d82da43f200ec01d1ece431c00e8035003e00b40008009010e022420180ed00722eeca1e90750452014c01f80370096440c7f3858100c6023c06187eb0fda45b443a83a109560e22025c037031a3f640008063011e030c3f587ed22da1f2c43a804b01e60e24243848b0292416201fc03500020024076803900a6022400e802d010e2eec83a80ef0806431c7dc8f87007e018c7df804b10ca47141c883890b520ef48c18fc0807303bc7d580ed000200d42018009218e013c7f18fd5007216b4034839110e645b40258fe700a74c8c22d404f8002018c0298391071216942d68061090e428c39a868b009e4ab2029c08f000221cc43a916d0fda030c4cb9323217a434c01c804b88fa01c201ad0c7003e0004202809501da03bc02590ad1f564334000859f1dd23f648208063011e03841c8909310e621d443b887b101a1fb444880c3006a41d424880370aee06940c281a70386047201ac0e12126063c000808723560f8486991f9200e12041d58035090e1f5407981488097025407780ed0002101401090c702aa012c83a90ad07c2401a025d0ad02aa401c0048fd1033a0004033848b0712012c24892cb21a63eac000806709160e2443b889510ea1fb402e8fe5221e023c2d4805280bb0004033848b071221dc44a88750fda167c7ec90d5011e014e3f78946809721e445b90cd115e434a017c34529d23a32016c00102c2057c0258e62803b055c820801d0122020404a87410596431c03e80e101020a8415e82c500a60174c09802d005e4c147a38ea1012640da029c0e10b0e11ec02980050769007604881570102431c04a82cb02d6161c00f808b0542410407082bd058a0adc7d18777014a01d400e981308f6017200ec4e7003a01da02ec05d24964292045c08102ae410400f80010296489402490fc80bb01740458000812727bc93f409181020b2c0ab904f2542056480a408ba61a493a03ec02105d501c62be83a080db00ac08d40618b5a16a48524009800201c486b80ed02de000404480ed001246fc036902f01de3f1401a807d011e0ffc884842708fe43dc1ce916b10de429c0c78061020e1f52036c00101da03bc0b783ff00023ec403690c480e31004038407d81da3f6a006c00d1ed901de165805300023ff44ad90fc801b055c825815920224a84165400982de03bc7d880010802437c00083ff209642e40aa80ed00ee032c20080b700fa00e4036902d001244444c3818a80130024130811f274e190c134828b222607fc83a847d001901b6213806d245d01f61ff90c480ef19dc86b83a3218901c6076816e80872d1409780428093028405c4047963204bc66e404582fe00840238045055d011e02383470395011e000803b171a01161438021008a2d14000803b01ea072a022c00b0001010e4318dab0ba62d12020c4f9046d00c61578031000e36146c590f91b1d00c64a195ef0fea3654892801a802b0cbc19082ae801f0284b3683c9022e3282002c0310082011400783c5076600c4020804500ee02f4021809d0092003c1e2807100fa0f3c00a83cd000a165472a804680fb163448140718aa60eca022c04100620274024804507860054021802b023601c408080fd01fd01c6408809d008200c40248045074e009402180cd01e1012693180fb24cd0116018804100860c7c18e404380e24b4a020c05f231603bc1668189006202dc04e85b30d1a42140a680428063017c084810d008206248c580311cfa03a42034041821203b402f8041021a042405b80950d16161c2d791cd0bd6045c08783a701ca4a24bff404182be058443686070312017c962804d004a105404840338212017cbff40318212017c8c580e901650016049807d000a00ae0af81e2800b024c002807d25a64bbc20a805f005650fc40880010cd60e940244015822e0e9401840058126017c002804500810016049805f000a005493380db24c5005600280930312005494d811b0312160c02f918b01264bbc2e0807d02f600ac40885eb08ee1392002c0050066017c049807d25a60106020918a800b024c1ed80048067022c019409382123e4c086408b83ca3d82032c34508620002002c189289e0012027c5532cf500f65da8e98802f098400b868b0011005e01e801700524a2c2d780ab23360be4176403d8b5e005c014928b007a466c17c403d80524cbc01e811f228d00f600b85ef00524a2c055840301de594c0324017802e0944053873f2171005e00b803d00021794027801f042d013e00b928b009e438a03fd6071f45013e3a090b0807b005c00080210bca042c324803d3086013c0b58017000217940858649068a0c84a74836f10ae216489088e527ca075490c89e11c79))) (q (ReplayFast.packedGroup 6 0x2ab2006c0090002000c005803b000e0014010801f1afe28646d58d950a0e0d4c097982b1232010c90d8ce31006202401483370fee239447d82af11e24bfc897945d26a232342bc869d02d100260008003001600ec0108009004636aa004c021000600040b182af007657bc0118d8e8007003c0038005004200242ee800d1b4e000c611851528ca0abc3fa8261010604ec89280ad191644d46c94003801e0084004800d1b4e00449d0800304fd003600280090bba141c04e800f000e008400f835300460a446c9967f21f25614c1588031b46348410887f7029a0b7ca3282af2616308a004c00f00120034008c021003e0164068807900822ae2006c00f00420274004814d055e00341978007000a008408895cd12821fd46c1817d05e235e2006c007000a008400b8d8e8013003c00380050042006c0088029055e27140048d8f062e0702004c005001e00840088029055e271400d80072742000c6c28c850382200489a400380020f0400a800923d603b4001819922890026004800c8023004405f801b001e001401082af138a0cd40028021038100460078007000a008400882af22b6271400bc3171aed004600d800f000e00140108017004a4d1487c8d1d1af2307c30a801128ca321c3fa87fb06ba2094b8d81eb04ad00960078021003312cc6cc4017800a00840118c27018e1fec4408d8300020f0404e80050042141c30a80110152323c06c82ef08b2005c20883970031008e0038a950001006e0078007000a008400f80011afe008c0cf8c2510c600443fa8c8d224a04ec00d8dab1f1605e2011c0050042003c01488bb055d005600084df078246ec389922123d649ec2a98284801f00ac0008025001e001c1a28321000a008400f80150ea228ac75690491cea3a6411c885710b253e40c889c719e607bc1c381ad244237ba00ac023017e001c1a280051d3237b40038321130621643fb83451d320094011802b105625dc48685f3013e041405f80050042311c68093a1302a033c06481ad118a00541758aea804700940078007068a3a6401180270059008e0038025068a3a64000800f004610c40028dee804700a400383451d32008c4158c488057009402c800f000e0d140028e99005641240328dee8057009402c80c5001e00ac016c007000a0194705402b800e0d1474c8059018a009e0118e28804b009c0078007068a0c84a748e99004a00a40168023005500b60028de4805720ac6294027801e02fc012c0070026001c1a28321000a53a474c90491bc9003e00780070042007c1b98857224a5fac01280271c6e03440e24027800e0d14010805900f500960028007068a1774486821129765744a32837310b2310c0148021004a0e1c9754025801e001400383450bba243410894bb2ba251946218bff013e17cc0828029019206b4c0a80cf020600ac010807b002b028412d833700421c4c1b08fd7142e54340fa91cb21ba2742007c001001e001c1a28430801f00ac0078065000d003e003832129d200142ee8007068a0c8448691270422352c17a8e3504960dba003c025004e007c00380152ba21fdc42c800f0a0604441ca8ed1166203445c34027804e003c0164027802a003c00f80070a06001401480250bba4cc409180bf170d009600f8044802b003c00f8021008a2d0a007c01f000e00140888021001e2cec4a082af018a09c2007c01f006d00160028021002a0abc007860728ba23b41ba92ff00dd0056002800f0042007c00080290c5e005405f802516862cf45778b49065628b43fa8027164e1c640e98b02804f0094010800f0c5e005406280490052001400f8311004e2b82012c001002a2a540128021017e001425f8d8e804b000400a80bf018a0014010801f168a2a546d540158052001401080bf002a307c6c28a2d0fea00140108d99003e030459f40158966001401084ab018a362a009c345130a3982002ce9d000a0c8400f94e9000d001600280130049001601980150062020c1a28001086200145e840338062020c0148015187e061c22e4031802a004c02f80ad006202fc01997e48063017c0568e12804b00145e74015803e001a009c01f000e0d144db800f80be4b140188503022200940c480130042007c000809f01d602d40b287f5224a005401a800f15de309c48c8f17183d00d60098189004a00c408880150a06027c0b287f5224a03ac0008021003e2d0c6d389191e2e364a007c189004a00c40888503013e05943ff88ef087602bc0778001074a0e9c02f802111360abc01a825100720254007826c80730624000843b01d60ff40ae4035800200341fe8986802b140c04f81650ffe23bc05a8001074a0e9c0108183017e0abc00a934d0ad6368c3098c2480630094010806e804b0c840008189074e017c00f8031006a1d5c04280bf1d3a001c4c18039082a0f048858024807321640908e12806b007c01a80379d3a001a01ac035068a017c26594832fe900d6000801f006200d41908a711d46026a01ac321003e2ed401e836f16ca00ce0c3885680630c84a748126805b007c1cc402b803e107c115805480270624000802d0d261a6404c801307fe0f0400f804500560004005803b00421154078809f00620054019836f007a2164ac88e128067008400a94e8802700b40098094805b00041fe803280570004005803b0042) (q (ReplayFast.packedGroup 3 0xd140008003001600ec19080051d3253a471380231c2100160048321000e0d1400180051d3253a4006802902c600bc4158de4801b001c00497e5001a0d1474c83210002000c01d8859032a07bc0118012801b001c00480052fca216447287f7064253a41a28e990002000c005803b004238546f78163105625dc48685f31c52312404f95511a0604141cd838729f200747c4860703560f243ef83ba80130004001803b004200240068019001a002400080030076001c0028021003e0d4c87c8d79001e0abc0148099183e51943fa9125016259fc32486950d2e176c0468ba5008e04646c2400f8042001c00690f90012) (ReplayFast.packedGroup 0 0x70012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39780 : (runProg 6 (evenMask 217) (s39780,get4 s39780 0) p39780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h28 h44 h64 h72 h76 h80 h84 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39780 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7216 u28 28),(R u1 Z4 1)⟩,⟨Z1101,Z4510,Z1101,Z1101⟩,⟨Z1854,Z5438,Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z5810,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z141,Z3675,(R (R (R Z7511 u24 24) u64 64) u88 88),Z141⟩,⟨Z1342,(R Z4663 u106 106),Z1342,Z1342⟩,⟨(R u44 Z2152 44),Z5531,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6064,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4190 u84 84),(R Z7742 u104 104),(R u65 Z447 65)⟩,⟨(R u93 Z1486 93),Z5221,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R Z5636 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3032,(R (R (R Z6490 u24 24) u64 64) u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4335,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1648 80),Z5306,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2532 49),Z5723,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3242,(R Z6857 u104 104),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R (R Z7247 u28 28) u64 64),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),Z4546,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5459,Z1924,Z1924⟩,⟨Z2764,(R Z5848 u106 106),Z2764,Z2764⟩⟩,⟨⟨(R u14 Z255 14),Z3762,(R (R Z7587 u28 28) u64 64),(R u14 Z255 14)⟩,⟨Z1360,Z4687,Z1360,Z1360⟩,⟨(R Z2239 u108 108),Z5555,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u113 Z2921 113),(R Z6202 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4226 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5243,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2409 109),Z5659,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,(R Z6572 u104 104),Z3051,Z3051⟩⟩,⟨⟨Z895,Z4376,Z895,Z895⟩,⟨Z1736,(R Z5361 u84 84),Z1736,Z1736⟩,⟨(R u49 Z2579 49),Z5746,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3298,Z6953,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R (R (R Z7335 u24 24) u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z1190,Z4583,Z1190,Z1190⟩,⟨Z1969,(R Z5489 u106 106),Z1969,Z1969⟩,⟨Z2783,Z5864,Z2783,Z2783⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3827,(R (R Z7647 u24 24) u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z1394,Z4707,Z1394,Z1394⟩,⟨(R u44 Z2259 44),Z5578,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2970,Z6388,Z2970,Z2970⟩⟩,⟨⟨Z556,Z4251,Z556,Z556⟩,⟨(R u29 Z1554 29),Z5263,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2492 49),(R Z5689 u106 106),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3096,Z6704,Z3096,Z3096⟩⟩,⟨⟨Z943,Z4420,Z943,Z943⟩,⟨(R u103 Z1796 103),(R Z5387 u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2617 113),(R Z5770 u106 106),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3314,(R Z7014 u104 104),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R Z7371 u104 104),(R u1 Z100 1)⟩,⟨(R u93 Z1292 93),Z4611,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2029 103),Z5505,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2821 103),Z5996,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z343,Z3868,(R (R Z7678 u24 24) u88 88),Z343⟩,⟨Z1446,(R Z5197 u84 84),Z1446,Z1446⟩,⟨(R u109 Z2318 109),Z5604,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3004,(R (R Z6456 u24 24) u88 88),Z3004,Z3004⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4293 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1592 93),Z5282,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),Z5705,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3181 u64 64),(R (R (R Z6818 u24 24) u28 28) u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z993,Z4468,Z993,Z993⟩,⟨Z1825,(R Z5412 u84 84),Z1825,Z1825⟩,⟨Z2666,Z5787,Z2666,Z2666⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,(R (R Z7232 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R Z1117 u24 24),Z4516,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1867 u104 104),Z5443,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2736,Z5815,Z2736,Z2736⟩⟩,⟨⟨(R u72 Z180 72),Z3690,Z7533,(R u72 Z180 72)⟩,⟨Z1346,(R Z4668 u106 106),Z1346,Z1346⟩,⟨(R u44 Z2197 44),Z5537,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2868,Z6092,Z2868,Z2868⟩⟩,⟨⟨(R u12 Z463 12),Z4200,(R Z7758 u64 64),(R u12 Z463 12)⟩,⟨(R u93 Z1490 93),(R Z5228 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5641,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3037,(R Z6522 u28 28),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4346,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5310,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),(R Z5734 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3258,Z6903,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z7256 u64 64),(R u65 Z34 65)⟩,⟨Z1148,Z4553,Z1148,Z1148⟩,⟨Z1940,Z5464,Z1940,Z1940⟩,⟨Z2771,(R Z5852 u106 106),Z2771,Z2771⟩⟩,⟨⟨(R u14 Z267 14),Z3767,(R (R (R Z7633 u24 24) u28 28) u88 88),(R u14 Z267 14)⟩,⟨Z1380,Z4692,Z1380,Z1380⟩,⟨(R u44 Z2245 44),(R Z5566 u106 106),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u113 Z2934 113),Z6244,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z513 12),Z4232,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1507 29),Z5248,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2420 109),Z5666,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u44 Z3060 44),(R Z6606 u104 104),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z908,Z4388,Z908,Z908⟩,⟨Z1754,(R Z5369 u84 84),Z1754,Z1754⟩,⟨(R u49 Z2589 49),Z5750,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3302,(R (R (R Z6971 u24 24) u28 28) u88 88),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R (R Z7341 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R Z1196 u88 88),(R Z4593 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5493 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,Z5868,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z328 72),Z3843,(R (R Z7654 u24 24) u88 88),(R u72 Z328 72)⟩,⟨Z1401,Z4716,Z1401,Z1401⟩,⟨(R u44 Z2263 44),Z5582,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2983,(R (R Z6404 u24 24) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R Z560 u76 76),(R Z4260 u84 84),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1564 29),Z5267,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2502 49),Z5693,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3102 u108 108),(R (R Z6752 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z959,(R Z4443 u106 106),Z959,Z959⟩,⟨Z1800,(R (R Z5398 u84 84) u106 106),Z1800,Z1800⟩,⟨Z2646,Z5774,Z2646,Z2646⟩,⟨Z3318,Z7054,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R (R Z7489 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1307,Z4619,Z1307,Z1307⟩,⟨Z2047,Z5509,Z2047,Z2047⟩,⟨Z2828,Z6008,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z380 72),Z3876,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u72 Z380 72)⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5206 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2322 109),Z5608,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3011,(R (R (R Z6463 u24 24) u88 88) u104 104),Z3011,Z3011⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4298 u84 84),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1606,(R Z5294 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2519 113),(R Z5710 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3201,(R (R Z6823 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z1013 u28 28),(R Z4486 u106 106),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R u44 Z1829 44),Z5421,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2676 u84 84),(R Z5798 u106 106),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3382,Z7174,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R (R (R Z7237 u24 24) u64 64) u88 88),(R u65 Z20 65)⟩,⟨(R Z1121 u24 24),Z4531,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1871,Z5449,Z1871,Z1871⟩,⟨Z2748,(R Z5840 u106 106),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z200 1),Z3729,(R (R Z7568 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1352,(R Z4672 u106 106),Z1352,Z1352⟩,⟨Z2209,Z5542,Z2209,Z2209⟩,⟨(R Z2888 u88 88),Z6170,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4207,(R (R Z7811 u64 64) u104 104),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1494 93),Z5232,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5645,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3043,(R (R Z6531 u28 28) u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4352,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5328 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z5738,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3263,(R Z6909 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R Z7291 u64 64),(R u1 Z38 1)⟩,⟨Z1167,(R Z4563 u106 106),Z1167,Z1167⟩,⟨Z1947,Z5470,Z1947,Z1947⟩,⟨Z2775,Z5856,Z2775,Z2775⟩⟩,⟨⟨(R u72 Z285 72),Z3774,(R (R (R Z7638 u24 24) u28 28) u88 88),(R u72 Z285 72)⟩,⟨(R Z1384 u28 28),Z4697,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5570 u106 106),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2947,Z6258,Z2947,Z2947⟩⟩,⟨⟨(R u12 Z522 12),Z4240,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),Z5254,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2424 109),Z5671,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3080,(R Z6620 u104 104),Z3080,Z3080⟩⟩,⟨⟨Z929,Z4402,Z929,Z929⟩,⟨Z1761,(R Z5377 u84 84),Z1761,Z1761⟩,⟨(R u113 Z2603 113),Z5755,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3306,(R (R (R Z6981 u24 24) u64 64) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3595,(R Z7348 u28 28),(R u65 Z70 65)⟩,⟨Z1254,Z4598,Z1254,Z1254⟩,⟨(R u103 Z2016 103),Z5497,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2802,Z5872,Z2802,Z2802⟩⟩,⟨⟨(R u72 Z332 72),Z3850,(R (R (R Z7663 u24 24) u88 88) u104 104),(R u72 Z332 72)⟩,⟨Z1407,Z4723,Z1407,Z1407⟩,⟨(R u45 Z2303 45),Z5586,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2993 u106 106),Z6428,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z564,(R Z4274 u84 84),Z564,Z564⟩,⟨(R u29 Z1568 29),Z5272,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z5697,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6766,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z980,Z4449,Z980,Z980⟩,⟨Z1815,(R (R Z5402 u84 84) u106 106),Z1815,Z1815⟩,⟨Z2651,Z5779,Z2651,Z2651⟩,⟨Z3325,Z7086,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R (R Z7502 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1327,(R Z4652 u106 106),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5522,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2832 103),Z6048,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3880,(R (R Z7706 u28 28) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1469 29),Z5212,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),Z5616,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3018,(R (R Z6474 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4317,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5298,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),Z5714,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3208,(R (R Z6831 u28 28) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z1065,Z4493,Z1065,Z1065⟩,⟨(R u44 Z1833 44),Z5427,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2680 u84 84),Z5802,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3433,(R (R Z7203 u24 24) u88 88),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R Z7243 u28 28),(R u65 Z24 65)⟩,⟨Z1139,Z4541,Z1139,Z1139⟩,⟨(R u109 Z1906 109),Z5454,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z5844 u106 106),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),Z3741,(R (R Z7575 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1356,Z4680,Z1356,Z1356⟩,⟨Z2235,Z5549,Z2235,Z2235⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6188 u24 24) u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z478 14),Z4216,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1498 93),Z5236,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),Z5653,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3047,Z6546,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4364,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1723,(R Z5354 u84 84),Z1723,Z1723⟩,⟨Z2575,Z5742,Z2575,Z2575⟩,⟨Z3294,(R (R Z6947 u24 24) u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7314,(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),Z4572,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1956,Z5476,Z1956,Z1956⟩,⟨Z2779,Z5860,Z2779,Z2779⟩⟩,⟨⟨(R Z298 u78 78),Z3810,(R (R (R (R Z7642 u24 24) u28 28) u64 64) u88 88),(R Z298 u78 78)⟩,⟨Z1390,Z4702,Z1390,Z1390⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5574,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2962,(R Z6358 u28 28),Z2962,Z2962⟩⟩,⟨⟨Z550,Z4246,Z550,Z550⟩,⟨(R u93 Z1533 93),Z5258,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2471 80),Z5678,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3087,Z6664,Z3087,Z3087⟩⟩,⟨⟨(R Z933 u84 84),Z4411,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1786 u39 39),(R (R Z5383 u84 84) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2613 113),Z5759,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3310,(R Z6993 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R Z7354 u104 104),(R u1 Z89 1)⟩,⟨Z1278,Z4603,Z1278,Z1278⟩,⟨(R (R u103 Z2025 103) u104 104),Z5501,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2817,(R (R Z5982 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3858,(R (R Z7673 u24 24) u88 88),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1411,Z4728,Z1411,Z1411⟩,⟨(R u109 Z2314 109),Z5598,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2997 u106 106),Z6444,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4280 u84 84),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1582 93),Z5276,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z5701,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6771 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z985 u84 84),Z4458,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1821,(R Z5408 u84 84),Z1821,Z1821⟩,⟨Z2659,Z5783,Z2659,Z2659⟩,⟨Z3337,(R (R (R Z7110 u24 24) u88 88) u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3649,(R (R Z7507 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R Z1333 u28 28),(R Z4658 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2133 u106 106),Z5527,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2841,(R (R Z6056 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z3884,(R (R Z7726 u28 28) u64 64),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),Z5217,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2331 45),(R Z5632 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3028,(R (R Z6482 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u80 Z756 80),Z4323,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1639,Z5302,Z1639,Z1639⟩,⟨(R u49 Z2527 49),Z5719,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3233 u64 64),Z6842,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u93 Z1082 93),Z4498,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z5431,Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z5806,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3454,Z7209,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R (R (R Z7227 u24 24) u28 28) u88 88),(R u1 Z7 1)⟩,⟨Z1105,Z4511,Z1105,Z1105⟩,⟨Z1860,Z5439,Z1860,Z1860⟩,⟨(R u113 Z2720 113),Z5811,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3677,(R Z7513 u28 28),(R u12 Z161 12)⟩,⟨Z1343,(R Z4664 u106 106),Z1343,Z1343⟩,⟨Z2156,Z5532,Z2156,Z2156⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6070 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z455,Z4194,(R Z7745 u104 104),Z455⟩,⟨(R u93 Z1487 93),Z5224,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5637 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3033,(R (R (R Z6492 u24 24) u64 64) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4336,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u80 Z1651 80),Z5307,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2549 113),Z5724,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3244,(R (R Z6862 u64 64) u104 104),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3528,Z7248,(R u65 Z30 65)⟩,⟨(R Z1145 u88 88),Z4547,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1934,Z5460,Z1934,Z1934⟩,⟨Z2768,(R Z5849 u106 106),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z256 14),Z3763,(R Z7608 u104 104),(R u14 Z256 14)⟩,⟨Z1374,Z4688,Z1374,Z1374⟩,⟨(R Z2240 u108 108),Z5556,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2927 113),(R Z6204 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4227 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1504 29),Z5245,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5662,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3052,Z6578,Z3052,Z3052⟩⟩,⟨⟨Z896,Z4378,Z896,Z896⟩,⟨Z1737,(R (R Z5366 u84 84) u106 106),Z1737,Z1737⟩,⟨(R u49 Z2586 49),Z5747,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3299,Z6956,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7337 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1192,Z4584,Z1192,Z1192⟩,⟨(R Z1971 u104 104),(R Z5490 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2784,Z5865,Z2784,Z2784⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3829,(R (R Z7648 u24 24) u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1395,Z4708,Z1395,Z1395⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5579,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2973,Z6396,Z2973,Z2973⟩⟩,⟨⟨Z557,Z4252,Z557,Z557⟩,⟨(R u29 Z1555 29),Z5264,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2493 49),(R Z5690 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3099 u108 108),(R Z6710 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z953,Z4422,Z953,Z953⟩,⟨(R u103 Z1797 103),(R Z5388 u84 84),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2626,(R Z5771 u106 106),Z2626,Z2626⟩,⟨Z3315,(R (R Z7015 u64 64) u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R (R Z7376 u64 64) u104 104),(R u1 Z101 1)⟩,⟨(R u93 Z1293 93),Z4612,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5506,Z2041,Z2041⟩,⟨Z2822,(R Z5998 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u103 Z344 103),Z3873,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u103 Z344 103)⟩,⟨Z1452,(R (R Z5201 u84 84) u106 106),Z1452,Z1452⟩,⟨(R u109 Z2319 109),Z5605,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3005,(R (R Z6458 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4294 u84 84),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u93 Z1593 93),Z5283,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),Z5706,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3182 u64 64),(R (R Z6819 u24 24) u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z999,Z4470,Z999,Z999⟩,⟨(R u44 Z1826 44),(R Z5414 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2668,Z5788,Z2668,Z2668⟩,⟨Z3357,(R Z7129 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3467,(R (R Z7233 u24 24) u88 88),(R u1 Z14 1)⟩,⟨(R Z1118 u24 24),(R Z4526 u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1868 u108 108),Z5445,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2742,Z5816,Z2742,Z2742⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3691,Z7536,(R (R Z191 u76 76) u84 84)⟩,⟨Z1347,(R Z4669 u106 106),Z1347,Z1347⟩,⟨(R u44 Z2198 44),Z5538,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2871,Z6118,Z2871,Z2871⟩⟩,⟨⟨(R u14 Z465 14),Z4202,(R Z7762 u64 64),(R u14 Z465 14)⟩,⟨(R u93 Z1491 93),Z5229,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z5642,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3038,(R Z6524 u28 28),Z3038,Z3038⟩⟩,⟨⟨Z830,Z4349,Z830,Z830⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5311,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z5735 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3259,(R (R Z6905 u24 24) u88 88),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z35,Z3538,Z7259,Z35⟩,⟨Z1160,Z4555,Z1160,Z1160⟩,⟨Z1943,(R Z5466 u106 106),Z1943,Z1943⟩,⟨Z2772,Z5853,Z2772,Z2772⟩⟩,⟨⟨(R Z270 u8 8),Z3769,(R (R (R Z7634 u24 24) u28 28) u88 88),(R Z270 u8 8)⟩,⟨(R Z1381 u28 28),Z4694,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5567 u106 106),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u113 Z2939 113),(R (R Z6246 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z517 12),Z4235,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5251 u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2421 109),Z5667,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u44 Z3066 44),(R Z6608 u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z926,(R Z4395 u106 106),Z926,Z926⟩,⟨Z1757,(R Z5371 u84 84),Z1757,Z1757⟩,⟨(R u49 Z2590 49),Z5751,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3303,(R (R (R Z6974 u24 24) u88 88) u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R (R (R Z7342 u24 24) u64 64) u88 88),(R u65 Z67 65)⟩,⟨(R Z1197 u88 88),(R Z4594 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1975,Z5494,Z1975,Z1975⟩,⟨Z2791,Z5869,Z2791,Z2791⟩⟩,⟨⟨(R u72 Z329 72),Z3845,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u72 Z329 72)⟩,⟨Z1404,Z4718,Z1404,Z1404⟩,⟨(R u45 Z2297 45),Z5583,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2985,(R Z6406 u28 28),Z2985,Z2985⟩⟩,⟨⟨(R Z561 u76 76),(R Z4262 u84 84),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),Z5268,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2504 49),Z5694,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨(R Z3103 u108 108),(R Z6753 u28 28),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z960,(R Z4444 u106 106),Z960,Z960⟩,⟨(R u103 Z1808 103),(R (R Z5399 u84 84) u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2647,Z5775,Z2647,Z2647⟩,⟨Z3319,(R (R Z7056 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3637,Z7491,(R u65 Z115 65)⟩,⟨Z1315,Z4620,Z1315,Z1315⟩,⟨(R Z2051 u39 39),(R Z5514 u106 106),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2829 103),Z6034,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3877,(R (R Z7689 u28 28) u104 104),(R u80 (R u72 Z381 72) 80)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5208,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R Z5610 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3012,(R (R (R Z6464 u24 24) u88 88) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4302 u84 84),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5295 u106 106),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2520 113),Z5711,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3205,(R (R Z6825 u24 24) u88 88),Z3205,Z3205⟩⟩,⟨⟨Z1042,(R Z4487 u106 106),Z1042,Z1042⟩,⟨Z1830,Z5422,Z1830,Z1830⟩,⟨(R Z2677 u84 84),(R Z5799 u106 106),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3384,(R (R Z7176 u24 24) u88 88),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7238 u28 28),(R u65 Z21 65)⟩,⟨Z1127,Z4535,Z1127,Z1127⟩,⟨(R Z1894 u39 39),Z5450,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2749,(R Z5841 u106 106),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z201 1),Z3733,(R (R (R Z7570 u24 24) u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1353,Z4675,Z1353,Z1353⟩,⟨Z2230,(R Z5544 u106 106),Z2230,Z2230⟩,⟨(R (R Z2889 u88 88) u104 104),Z6171,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z474 12),Z4210,(R (R Z7816 u64 64) u104 104),(R u12 Z474 12)⟩,⟨(R u93 Z1495 93),Z5233,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,Z5646,Z2382,Z2382⟩,⟨Z3044,Z6536,Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4358,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5335 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z5739,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3291,Z6918,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R (R Z7308 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R Z1169 u24 24),(R Z4564 u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,Z5471,Z1948,Z1948⟩,⟨Z2776,Z5857,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z286 72),Z3793,(R (R (R Z7639 u24 24) u28 28) u88 88),(R u72 Z286 72)⟩,⟨(R Z1385 u28 28),Z4698,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z5571 u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2953,Z6350,Z2953,Z2953⟩⟩,⟨⟨Z530,Z4242,Z530,Z530⟩,⟨(R u93 Z1528 93),Z5255,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2435,Z5675,Z2435,Z2435⟩,⟨Z3082,(R (R Z6628 u64 64) u104 104),Z3082,Z3082⟩⟩,⟨⟨(R Z930 u84 84),Z4403,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1762 u106 106),(R Z5379 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2604 113),Z5756,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3307,(R Z6982 u28 28),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,(R Z7351 u28 28),(R u65 Z71 65)⟩,⟨(R u29 Z1255 29),Z4599,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2021 103),Z5498,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2805,Z5958,Z2805,Z2805⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3854,(R (R (R Z7664 u24 24) u88 88) u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1408,Z4724,Z1408,Z1408⟩,⟨(R u45 Z2304 45),Z5592,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2994,Z6432,Z2994,Z2994⟩⟩,⟨⟨(R u12 Z567 12),(R Z4275 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1569 29),Z5273,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z5698,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6767 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z981,Z4450,Z981,Z981⟩,⟨Z1818,(R Z5403 u84 84),Z1818,Z1818⟩,⟨Z2652,Z5780,Z2652,Z2652⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R (R Z7503 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R Z1328 u28 28),(R Z4654 u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2121 109),Z5523,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2833 103),Z6050,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z406,Z3881,(R (R Z7707 u28 28) u104 104),Z406⟩,⟨(R u29 Z1470 29),Z5213,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2328 109),(R Z5618 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3021,(R (R Z6476 u24 24) u88 88),Z3021,Z3021⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4318,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5299,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2524 49),Z5715,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R Z6834 u28 28),Z3209,Z3209⟩⟩,⟨⟨(R u93 Z1070 93),Z4494,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z5428,Z1834,Z1834⟩,⟨Z2681,Z5803,Z2681,Z2681⟩,⟨Z3434,(R Z7204 u28 28),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z7244 u28 28),(R u65 Z25 65)⟩,⟨Z1140,Z4542,Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5455,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2757,(R Z5845 u106 106),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R (R Z7576 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1357,Z4682,Z1357,Z1357⟩,⟨(R Z2236 u108 108),Z5550,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2893,(R Z6190 u28 28),Z2893,Z2893⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4219,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1499 93),(R Z5240 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),(R Z5656 u106 106),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3048,Z6548,Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4366,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R (R Z5356 u84 84) u106 106),Z1733,Z1733⟩,⟨(R u49 Z2576 49),Z5743,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3295,(R Z6948 u28 28),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R (R Z7320 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R Z1173 u24 24),Z4575,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1957,Z5478,Z1957,Z1957⟩,⟨Z2780,Z5861,Z2780,Z2780⟩⟩,⟨⟨Z300,Z3813,(R (R Z7643 u24 24) u88 88),Z300⟩,⟨Z1391,Z4703,Z1391,Z1391⟩,⟨(R u44 Z2256 44),Z5575,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2964,(R Z6360 u28 28),Z2964,Z2964⟩⟩,⟨⟨Z551,Z4247,Z551,Z551⟩,⟨(R u93 Z1535 93),Z5259,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2477 80),Z5679,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3089,Z6668,Z3089,Z3089⟩⟩,⟨⟨Z934,Z4415,Z934,Z934⟩,⟨(R Z1787 u39 39),(R Z5384 u84 84),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2614 113),Z5760,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3311,(R Z7000 u64 64),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z7356,(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z4604,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5502,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2818,(R (R Z5984 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨Z340,Z3859,(R (R Z7674 u24 24) u88 88),Z340⟩,⟨Z1412,Z4730,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R Z5601 u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2998 u106 106),(R (R (R Z6450 u24 24) u28 28) u88 88),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R (R Z4286 u84 84) u106 106),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),(R Z5278 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z5702,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6794 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4462,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1822,(R Z5409 u84 84),Z1822,Z1822⟩,⟨Z2660,Z5784,Z2660,Z2660⟩,⟨Z3339,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R (R Z7508 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1335,(R Z4659 u106 106),Z1335,Z1335⟩,⟨Z2146,Z5528,Z2146,Z2146⟩,⟨Z2843,(R Z6058 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R (R Z7731 u28 28) u64 64),(R u65 Z440 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5218,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2332 45),(R Z5633 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3029,(R (R Z6484 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u80 Z757 80),Z4326,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1642 80),Z5303,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2528 49),Z5720,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3234 u64 64),(R Z6847 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u93 Z1083 93),Z4500,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1838 44),Z5432,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2708 113),Z5807,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3455,Z7212,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R (R Z7228 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z1114,Z4512,Z1114,Z1114⟩,⟨(R (R Z1865 u104 104) u108 108),Z5441,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2731,Z5813,Z2731,Z2731⟩⟩,⟨⟨(R Z164 u8 8),Z3679,Z7522,(R Z164 u8 8)⟩,⟨Z1344,(R Z4666 u106 106),Z1344,Z1344⟩,⟨Z2161,(R Z5535 u106 106),Z2161,Z2161⟩,⟨(R (R Z2865 u24 24) u64 64),Z6080,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z459,Z4195,(R Z7746 u104 104),Z459⟩,⟨(R u93 Z1488 93),Z5225,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z5638,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3034,(R (R Z6504 u28 28) u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u80 Z813 80),(R Z4342 u106 106),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1654 u88 88),Z5308,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2550 113),(R Z5732 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3245,Z6887,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7251,(R u65 Z31 65)⟩,⟨Z1146,Z4550,Z1146,Z1146⟩,⟨Z1936,Z5461,Z1936,Z1936⟩,⟨Z2769,(R Z5850 u106 106),Z2769,Z2769⟩⟩,⟨⟨(R u14 Z264 14),Z3764,(R Z7610 u104 104),(R u14 Z264 14)⟩,⟨Z1375,Z4690,Z1375,Z1375⟩,⟨Z2241,Z5557,Z2241,Z2241⟩,⟨(R u113 Z2928 113),Z6216,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4228 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1505 29),Z5246,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z5663,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3054,Z6594,Z3054,Z3054⟩⟩,⟨⟨Z906,Z4380,Z906,Z906⟩,⟨Z1750,(R Z5367 u84 84),Z1750,Z1750⟩,⟨(R u49 Z2587 49),Z5748,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3300,Z6957,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R (R Z7338 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z1193,Z4587,Z1193,Z1193⟩,⟨(R Z1972 u104 104),(R Z5491 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,Z5866,Z2785,Z2785⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3830,(R (R (R Z7651 u24 24) u64 64) u88 88),(R (R Z324 u8 8) u39 39)⟩,⟨Z1396,Z4710,Z1396,Z1396⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5580,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2976,(R (R Z6402 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z558,(R Z4254 u84 84),Z558,Z558⟩,⟨(R u29 Z1556 29),Z5265,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2497 49),(R Z5691 u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3100,(R Z6712 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z954,Z4426,Z954,Z954⟩,⟨(R u103 Z1798 103),(R Z5389 u84 84),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2628,(R Z5772 u106 106),Z2628,Z2628⟩,⟨Z3316,(R Z7026 u64 64),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,(R Z7387 u64 64),(R u1 Z102 1)⟩,⟨(R u93 Z1299 93),Z4615,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z5507,Z2042,Z2042⟩,⟨(R u103 Z2823 103),(R Z6000 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z345 103),Z3874,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u103 Z345 103)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5203 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2320 109),Z5606,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3006,(R (R Z6460 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4295 u84 84),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u93 Z1594 93),(R Z5292 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),Z5707,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3183,(R (R Z6820 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z1005,Z4476,Z1005,Z1005⟩,⟨(R u44 Z1827 44),(R Z5417 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2671,(R Z5796 u106 106),Z2671,Z2671⟩,⟨Z3372,(R Z7146 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R (R Z7234 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R Z1119 u24 24),(R Z4527 u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5447 u106 106),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2743,(R Z5838 u106 106),Z2743,Z2743⟩⟩,⟨⟨Z194,Z3715,Z7555,Z194⟩,⟨Z1348,(R Z4670 u106 106),Z1348,Z1348⟩,⟨(R u44 Z2199 44),Z5539,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2877,(R (R Z6122 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4203,(R Z7770 u104 104),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1492 93),Z5230,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z5643,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3041,(R Z6526 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4350,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5312,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R Z5736 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3260,(R Z6906 u28 28),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,(R (R Z7271 u64 64) u104 104),(R u1 Z36 1)⟩,⟨Z1161,Z4556,Z1161,Z1161⟩,⟨Z1945,Z5468,Z1945,Z1945⟩,⟨Z2773,Z5854,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z276 72),Z3771,(R (R (R (R Z7635 u24 24) u28 28) u88 88) u104 104),(R u72 Z276 72)⟩,⟨(R Z1382 u28 28),Z4695,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u44 Z2248 44),(R Z5568 u106 106),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2942,(R (R Z6248 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u12 Z518 12),Z4236,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1509 29),Z5252,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5668,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z6612 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z927,Z4399,Z927,Z927⟩,⟨(R Z1759 u106 106),(R Z5373 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2591 49),Z5752,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3304,(R (R Z6976 u24 24) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R Z7344 u28 28),(R u65 Z68 65)⟩,⟨(R Z1198 u88 88),(R Z4595 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1976 u104 104),Z5495,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2794,Z5870,Z2794,Z2794⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3847,(R (R (R Z7661 u24 24) u88 88) u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1405,Z4720,Z1405,Z1405⟩,⟨(R u45 Z2299 45),Z5584,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2987,Z6414,Z2987,Z2987⟩⟩,⟨⟨(R Z562 u76 76),(R Z4266 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R Z5270 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z5695,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3104 u108 108),Z6754,(R Z3104 u108 108),(R Z3104 u108 108)⟩⟩,⟨⟨Z962,Z4446,Z962,Z962⟩,⟨(R u103 Z1809 103),(R (R Z5400 u84 84) u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2648,Z5776,Z2648,Z2648⟩,⟨Z3320,(R (R Z7083 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,Z7495,(R u65 Z116 65)⟩,⟨Z1316,(R Z4650 u106 106),Z1316,Z1316⟩,⟨(R (R Z2052 u8 8) u39 39),Z5515,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2830 103),Z6036,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3878,(R Z7691 u28 28),(R u80 (R u72 Z384 72) 80)⟩,⟨(R (R Z1465 u76 76) u84 84),Z5209,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2324 109),Z5612,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3016,(R (R Z6470 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z724,(R Z4306 u84 84),Z724,Z724⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5296 u106 106),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2521 113),Z5712,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3206,(R (R (R Z6828 u24 24) u64 64) u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u29 Z1044 29),Z4490,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z5425,Z1831,Z1831⟩,⟨(R Z2678 u84 84),(R Z5800 u106 106),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3385,(R Z7177 u28 28),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R (R Z7240 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z1128,Z4536,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5452,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2750,(R Z5842 u106 106),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z206 1),Z3735,(R (R Z7572 u24 24) u88 88),(R u1 Z206 1)⟩,⟨Z1354,Z4676,Z1354,Z1354⟩,⟨Z2231,Z5546,Z2231,Z2231⟩,⟨(R (R Z2890 u88 88) u104 104),Z6184,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z475 12),Z4211,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1496 93),Z5234,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z5648,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3045,(R Z6538 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4360,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5347 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z5740,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3292,(R Z6924 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,Z7310,(R u1 Z40 1)⟩,⟨(R Z1170 u24 24),Z4568,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1949,Z5472,Z1949,Z1949⟩,⟨Z2777,Z5858,Z2777,Z2777⟩⟩,⟨⟨(R u72 Z289 72),Z3794,(R (R (R Z7640 u24 24) u28 28) u88 88),(R u72 Z289 72)⟩,⟨Z1388,Z4699,Z1388,Z1388⟩,⟨(R u44 Z2253 44),Z5572,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2958,(R (R Z6354 u24 24) u88 88),Z2958,Z2958⟩⟩,⟨⟨Z531,Z4243,Z531,Z531⟩,⟨(R u93 Z1530 93),Z5256,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u44 Z2440 44),Z5676,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3083,Z6656,Z3083,Z3083⟩⟩,⟨⟨(R Z931 u84 84),Z4404,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1763 u106 106),(R Z5380 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2605 113),Z5757,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3308,(R (R Z6984 u28 28) u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z87,Z3613,(R (R Z7352 u28 28) u64 64),Z87⟩,⟨(R u29 Z1266 29),Z4600,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2022 103),Z5499,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2815,Z5974,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z334 72),Z3855,(R (R (R Z7665 u24 24) u88 88) u104 104),(R u72 Z334 72)⟩,⟨Z1409,Z4726,Z1409,Z1409⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5593,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z2995 u106 106),Z6434,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4277 u84 84),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1580 93),Z5274,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),Z5699,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6768 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z983 u84 84),Z4451,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1819,(R Z5404 u84 84),Z1819,Z1819⟩,⟨Z2653,Z5781,Z2653,Z2653⟩,⟨Z3327,(R Z7099 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R (R (R Z7504 u24 24) u88 88) u104 104),(R u65 Z126 65)⟩,⟨(R Z1329 u28 28),(R Z4655 u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2122 109),(R Z5525 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2835,Z6052,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R (R (R Z7711 u28 28) u64 64) u104 104),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R Z5215 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2329,Z5620,Z2329,Z2329⟩,⟨Z3023,(R (R Z6478 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4321,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5300,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2525 49),Z5716,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3211,(R (R Z6838 u28 28) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u93 Z1076 93),Z4495,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1835 44),Z5429,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u49 Z2682 49),Z5804,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3451,Z7205,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,(R Z7245 u28 28),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),Z4543,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5457 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2762,(R Z5846 u106 106),Z2762,Z2762⟩⟩,⟨⟨Z244,Z3758,(R (R (R Z7577 u24 24) u64 64) u88 88),Z244⟩,⟨Z1358,Z4684,Z1358,Z1358⟩,⟨(R Z2237 u108 108),(R Z5552 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u49 Z2895 49),(R Z6191 u28 28),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4220,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1501 29),Z5241,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),Z5657,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3049,Z6552,Z3049,Z3049⟩⟩,⟨⟨Z883,Z4370,Z883,Z883⟩,⟨Z1734,(R Z5358 u84 84),Z1734,Z1734⟩,⟨(R u49 Z2577 49),Z5744,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3296,Z6949,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R Z7321 u28 28),(R u1 Z44 1)⟩,⟨Z1186,Z4579,Z1186,Z1186⟩,⟨Z1967,Z5480,Z1967,Z1967⟩,⟨Z2781,Z5862,Z2781,Z2781⟩⟩,⟨⟨Z314,Z3823,(R (R (R Z7644 u24 24) u88 88) u104 104),Z314⟩,⟨Z1392,Z4704,Z1392,Z1392⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5576,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2965,Z6368,Z2965,Z2965⟩⟩,⟨⟨Z554,Z4248,Z554,Z554⟩,⟨(R Z1552 u78 78),(R Z5261 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z5687 u106 106),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3091,Z6680,Z3091,Z3091⟩⟩,⟨⟨Z936,Z4416,Z936,Z936⟩,⟨(R Z1788 u39 39),(R Z5385 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2615 113),(R Z5768 u106 106),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3312,(R Z7001 u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z7362 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z4608,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5503,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2819 103),Z5990,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z341 103),Z3861,(R (R Z7675 u24 24) u88 88),(R u103 Z341 103)⟩,⟨Z1440,Z4731,Z1440,Z1440⟩,⟨(R u109 Z2316 109),Z5602,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2999,(R (R (R Z6452 u24 24) u28 28) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4288 u84 84) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1590 93),Z5280,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z5703,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3158,(R (R Z6806 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z988,Z4466,Z988,Z988⟩,⟨(R u44 Z1823 44),(R Z5410 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2662,Z5785,Z2662,Z2662⟩,⟨Z3341,(R Z7118 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R (R Z7509 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1336,(R Z4660 u106 106),Z1336,Z1336⟩,⟨(R u44 Z2150 44),Z5529,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2846,(R Z6060 u28 28),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R Z7733 u104 104),(R u65 Z441 65)⟩,⟨(R u93 Z1484 93),Z5219,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5634 u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3030,(R (R Z6486 u24 24) u88 88),Z3030,Z3030⟩⟩,⟨⟨(R u80 Z758 80),Z4332,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u80 Z1644 80),Z5304,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2530 49),Z5721,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3235 u64 64),(R Z6848 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1091,Z4502,Z1091,Z1091⟩,⟨Z1847,Z5434,Z1847,Z1847⟩,⟨(R u113 Z2713 113),Z5808,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3456,Z7213,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R (R (R Z7230 u24 24) u88 88) u104 104),(R u1 Z11 1)⟩,⟨(R Z1116 u24 24),Z4515,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5442,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2734,Z5814,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z174 72),Z3689,Z7529,(R u72 Z174 72)⟩,⟨Z1345,(R Z4667 u106 106),Z1345,Z1345⟩,⟨Z2189,Z5536,Z2189,Z2189⟩,⟨Z2867,Z6084,Z2867,Z2867⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4198,(R (R Z7747 u64 64) u104 104),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1489 93),Z5226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5640,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3035,(R Z6516 u28 28),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4343 u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5309,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R Z5733 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3255,(R Z6893 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7252,(R u65 Z32 65)⟩,⟨(R Z1147 u88 88),Z4551,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1937,Z5463,Z1937,Z1937⟩,⟨Z2770,(R Z5851 u106 106),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z265 14),Z3765,(R Z7622 u64 64),(R u14 Z265 14)⟩,⟨Z1376,Z4691,Z1376,Z1376⟩,⟨(R u44 Z2243 44),Z5558,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u113 Z2933 113),Z6224,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z4230,Z512,Z512⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5247,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5665 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u44 Z3055 44),(R Z6598 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z907,Z4387,Z907,Z907⟩,⟨Z1751,(R Z5368 u84 84),Z1751,Z1751⟩,⟨(R u49 Z2588 49),Z5749,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3301,(R (R Z6959 u24 24) u88 88),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R (R Z7339 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R Z1195 u88 88),Z4588,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5492 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2786,Z5867,Z2786,Z2786⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3842,(R (R (R Z7652 u24 24) u88 88) u104 104),(R (R Z325 u8 8) u39 39)⟩,⟨Z1400,Z4712,Z1400,Z1400⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5581,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2979,(R (R Z6403 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R Z559 u76 76),(R Z4258 u84 84),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1557 29),Z5266,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2500 49),(R Z5692 u106 106),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3101 u108 108),(R Z6723 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z955,(R Z4442 u106 106),Z955,Z955⟩,⟨Z1799,(R (R Z5397 u84 84) u106 106),Z1799,Z1799⟩,⟨Z2645,(R Z5773 u106 106),Z2645,Z2645⟩,⟨Z3317,(R Z7042 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,(R Z7391 u64 64),(R u1 Z103 1)⟩,⟨Z1304,Z4618,Z1304,Z1304⟩,⟨Z2044,Z5508,Z2044,Z2044⟩,⟨(R u103 Z2827 103),Z6006,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u103 Z346 103),Z3875,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u103 Z346 103)⟩,⟨(R Z1462 u76 76),(R Z5204 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2321 109),Z5607,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3009,(R (R (R Z6462 u24 24) u88 88) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4296 u84 84),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u93 Z1595 93),(R Z5293 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),Z5708,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3195,(R (R (R Z6821 u24 24) u88 88) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z1011 u24 24) u28 28),Z4478,(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1828,Z5419,Z1828,Z1828⟩,⟨Z2675,(R Z5797 u106 106),Z2675,Z2675⟩,⟨Z3375,(R Z7149 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z7235 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z1120,(R Z4528 u106 106),Z1120,Z1120⟩,⟨(R (R Z1870 u104 104) u108 108),Z5448,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2745,(R Z5839 u106 106),Z2745,Z2745⟩⟩,⟨⟨(R u1 Z195 1),Z3726,(R (R (R Z7567 u24 24) u28 28) u88 88),(R u1 Z195 1)⟩,⟨Z1349,(R Z4671 u106 106),Z1349,Z1349⟩,⟨Z2203,Z5541,Z2203,Z2203⟩,⟨(R Z2887 u104 104),(R (R Z6124 u24 24) u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4206,(R Z7806 u104 104),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1493 93),Z5231,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z5644,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3042,(R (R Z6530 u28 28) u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4351,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),(R Z5737 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3261,Z6907,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,(R Z7282 u64 64),(R u1 Z37 1)⟩,⟨Z1164,(R Z4561 u106 106),Z1164,Z1164⟩,⟨Z1946,Z5469,Z1946,Z1946⟩,⟨Z2774,Z5855,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z277 72),Z3773,(R (R (R Z7637 u24 24) u28 28) u88 88),(R u72 Z277 72)⟩,⟨(R Z1383 u28 28),Z4696,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z5569 u106 106),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2946,(R Z6250 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z519 12),Z4238,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5253,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5670,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3079,(R Z6616 u104 104),Z3079,Z3079⟩⟩,⟨⟨Z928,Z4400,Z928,Z928⟩,⟨(R Z1760 u106 106),(R (R Z5375 u84 84) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2602 113),(R Z5754 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3305,(R (R Z6980 u24 24) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R (R Z7345 u28 28) u104 104),(R u65 Z69 65)⟩,⟨(R Z1199 u88 88),(R Z4596 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2015 103),Z5496,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,Z5871,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z331 72),Z3848,(R (R (R Z7662 u24 24) u88 88) u104 104),(R u72 Z331 72)⟩,⟨Z1406,Z4722,Z1406,Z1406⟩,⟨(R u45 Z2300 45),Z5585,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,Z6426,Z2990,Z2990⟩⟩,⟨⟨(R Z563 u76 76),(R Z4270 u84 84),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1567 29),Z5271,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z5696,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3105,(R Z6756 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z979,Z4448,Z979,Z979⟩,⟨(R u103 Z1810 103),(R (R Z5401 u84 84) u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2649,Z5777,Z2649,Z2649⟩,⟨Z3321,Z7085,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R (R (R Z7501 u24 24) u28 28) u88 88),(R u65 Z117 65)⟩,⟨Z1317,(R Z4651 u106 106),Z1317,Z1317⟩,⟨(R (R Z2053 u8 8) u39 39),Z5516,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2831,Z6046,Z2831,Z2831⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3879,(R Z7692 u28 28),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1468 29),Z5211,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z5615,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3017,(R (R Z6472 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4310 u84 84),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5297 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2522,Z5713,Z2522,Z2522⟩,⟨Z3207,(R Z6829 u28 28),Z3207,Z3207⟩⟩,⟨⟨(R u29 Z1057 29),Z4492,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u44 Z1832 44),Z5426,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2679 u84 84),(R Z5801 u106 106),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3427,(R Z7180 u104 104),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R Z7242 u28 28),(R u65 Z23 65)⟩,⟨Z1131,Z4538,Z1131,Z1131⟩,⟨(R u109 Z1905 109),Z5453,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2751,(R Z5843 u106 106),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z221 65),Z3739,(R (R Z7573 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1355,Z4678,Z1355,Z1355⟩,⟨Z2233,Z5547,Z2233,Z2233⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6186 u24 24) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u14 Z476 14),Z4215,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u93 Z1497 93),Z5235,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),Z5652,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3046,(R Z6540 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4362,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R Z5352 u84 84),Z1712,Z1712⟩,⟨Z2574,Z5741,Z2574,Z2574⟩,⟨Z3293,Z6946,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7311,(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),Z4569,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1950,(R Z5474 u106 106),Z1950,Z1950⟩,⟨Z2778,Z5859,Z2778,Z2778⟩⟩,⟨⟨Z292,Z3799,(R (R (R Z7641 u24 24) u28 28) u88 88),Z292⟩,⟨Z1389,Z4700,Z1389,Z1389⟩,⟨(R u44 Z2254 44),Z5573,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2959,(R (R Z6356 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨Z538,Z4244,Z538,Z538⟩,⟨(R u93 Z1531 93),Z5257,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5677,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3085,Z6660,Z3085,Z3085⟩⟩,⟨⟨(R Z932 u84 84),Z4410,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1765,(R Z5381 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z5758,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3309,(R Z6987 u28 28),Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z7353,Z88⟩,⟨(R u29 Z1267 29),Z4602,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5500,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2816 103),Z5978,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3856,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1410,Z4727,Z1410,Z1410⟩,⟨(R u109 Z2313 109),Z5595,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2996 u106 106),Z6436,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z4278 u84 84),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1581 93),Z5275,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),Z5700,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6769,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z984 u84 84),Z4452,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1820 44),(R Z5407 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2654,Z5782,Z2654,Z2654⟩,⟨Z3335,(R (R (R Z7107 u24 24) u28 28) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R (R Z7506 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R Z1330 u28 28),(R Z4656 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u109 Z2128 109),Z5526,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,(R (R Z6054 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),Z3883,(R (R Z7722 u28 28) u64 64),(R u1 Z414 1)⟩,⟨(R u29 Z1474 29),Z5216,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2330 45),Z5622,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3026,(R (R Z6480 u24 24) u88 88),Z3026,Z3026⟩⟩,⟨⟨(R u80 Z755 80),Z4322,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u80 Z1638 80),Z5301,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2526 49),(R Z5718 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3232 u64 64),(R Z6840 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u93 Z1077 93),Z4496,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1836 44),Z5430,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u49 Z2687 49),Z5805,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3452,Z7206,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R Z7246 u28 28),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),Z4544,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1917 109),Z5458,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2763,(R Z5847 u106 106),Z2763,Z2763⟩⟩,⟨⟨Z247,Z3759,(R Z7583 u28 28),Z247⟩,⟨Z1359,Z4686,Z1359,Z1359⟩,⟨(R Z2238 u108 108),Z5554,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u49 Z2902 49),(R Z6192 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4225 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1502 29),Z5242,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z5658,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3050,(R Z6570 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z894,Z4374,Z894,Z894⟩,⟨Z1735,(R Z5359 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2578 49),Z5745,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3297,Z6950,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R (R (R Z7332 u24 24) u28 28) u88 88),(R u1 Z45 1)⟩,⟨Z1187,Z4580,Z1187,Z1187⟩,⟨Z1968,(R Z5488 u106 106),Z1968,Z1968⟩,⟨Z2782,Z5863,Z2782,Z2782⟩⟩,⟨⟨Z317,Z3826,(R (R Z7646 u24 24) u88 88),Z317⟩,⟨Z1393,Z4706,Z1393,Z1393⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5577,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2967,Z6378,Z2967,Z2967⟩⟩,⟨⟨Z555,Z4250,Z555,Z555⟩,⟨Z1553,Z5262,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z5688 u106 106),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3093,Z6696,Z3093,Z3093⟩⟩,⟨⟨Z941,Z4418,Z941,Z941⟩,⟨Z1789,(R Z5386 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2616 113),(R Z5769 u106 106),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3313,(R Z7013 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,Z7364,(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),Z4609,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5504,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2820,Z5992,Z2820,Z2820⟩⟩,⟨⟨(R u103 Z342 103),Z3866,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u103 Z342 103)⟩,⟨Z1443,Z4732,Z1443,Z1443⟩,⟨(R u109 Z2317 109),Z5603,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3000,(R (R Z6454 u24 24) u88 88),Z3000,Z3000⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4290 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1591 93),Z5281,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z5704,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3180 u64 64),(R Z6807 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z992,Z4467,Z992,Z992⟩,⟨Z1824,(R Z5411 u84 84),Z1824,Z1824⟩,⟨Z2665,Z5786,Z2665,Z2665⟩,⟨Z3351,(R (R Z7120 u28 28) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R (R Z7510 u24 24) u88 88),Z139⟩,⟨Z1341,(R Z4662 u106 106),Z1341,Z1341⟩,⟨(R u44 Z2151 44),Z5530,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2852,Z6062,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z446 65),Z3963,(R Z7740 u64 64),(R u65 Z446 65)⟩,⟨(R u93 Z1485 93),Z5220,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z5635 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3031,(R (R Z6488 u24 24) u88 88),Z3031,Z3031⟩⟩,⟨⟨Z776,Z4334,Z776,Z776⟩,⟨Z1645,Z5305,Z1645,Z1645⟩,⟨(R u49 Z2531 49),Z5722,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3237,Z6850,Z3237,Z3237⟩⟩,⟨⟨Z1095,Z4506,Z1095,Z1095⟩,⟨Z1848,(R Z5436 u106 106),Z1848,Z1848⟩,⟨(R u113 Z2714 113),Z5809,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3458,(R (R Z7215 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39780 ok39780)
