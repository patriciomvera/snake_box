import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s30189 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539277) (lf 57349) (lf 57349)) (node (lf 130304007577765) (lf 954862082686615568) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 8855401025763917086774) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 936845488643768368) (lf 16040960235) (lf 16040960235))) (node (node (lf 909820592747806859) (lf 3473789) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131953275027628) (lf 7084360459103108497438) (lf 131953275027628) (lf 131953275027628)) (node (lf 62128917192721) (lf 1008923970718318670) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584161873) (lf 6493920524759159963662) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087049461892) (lf 1080971124496269356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 864785691690139692) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 1130517865612050452) (lf 778315) (lf 778315)) (node (lf 2007273) (lf 9076590800270807924758) (lf 2007273) (lf 2007273))) (node (node (lf 88255274414894044026257412) (lf 1135019269370642508) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 9298113871936450363438) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 1130533264412213352) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 7305739412282139934768) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 61026049777679) (lf 105558351282192) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 8855355995265201438784) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 1098986070345678916) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 109964249595920) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 7822284265248361283614) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309199059) (lf 137998105640972) (lf 16309199059) (lf 16309199059)) (node (lf 8892402629997261095088) (lf 8781388847497343172622) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 819742003734659206) (lf 864790095440904244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499763) (lf 8265096202707324796972) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 1130517866685792292) (lf 6510321749) (lf 6510321749)) (node (lf 1139548161054572732) (lf 7674593222366639472676) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127005338427527) (lf 1008923970718318659) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 7896071253637961613364) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 792711608869978126) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 8707746009480191049784) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 1080976068271767568) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707800064226900869260) (lf 9298239982621621616704) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 1108013060809736296) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206178758790) (lf 783715955963707422) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 1008893184392675358) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443416725) (lf 138004548092012) (lf 16443416725) (lf 16443416725)) (node (lf 13724936101522781798484) (lf 9076734911060837531662) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1548429) (lf 900825489529700416) (lf 1548429) (lf 1548429)) (node (lf 1548349) (lf 7379517380278345973806) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1130512369932877872) (lf 6510338135) (lf 6510338135)) (node (lf 7584096321) (lf 7305793448880598712356) (lf 7584096321) (lf 7584096321))) (node (node (lf 7046897713) (lf 864777994168942608) (lf 7046897713) (lf 7046897713)) (node (lf 8412670170696942895236) (lf 8265096207105371308084) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 747680010642702358) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 8781713156148537688168) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134610055) (lf 3178869) (lf 10134610055) (lf 10134610055)) (node (lf 35737416622097) (lf 1135039055815114768) (lf 35737416622097) (lf 35737416622097)) (node (lf 62127843434573) (lf 1008918473160114252) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436235950) (lf 8781388846397831544844) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 82814444134824463330082835) (lf 1008913529518686238) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855654) (lf 8264925065921484406828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577650839) (lf 1130537656284774412) (lf 16577650839) (lf 16577650839)) (node (lf 7986798647) (lf 8560181044298291658772) (lf 7986798647) (lf 7986798647))) (node (node (lf 1843359) (lf 1135012670153392192) (lf 1843359) (lf 1843359)) (node (lf 2072765) (lf 7822320302841473335342) (lf 2072765) (lf 2072765)) (node (lf 1843423) (lf 1130531062973005892) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 8707908128071660404772) (lf 3375377) (lf 3375377))) (node (node (lf 26941055131685) (lf 1080958476085461008) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259987013) (lf 7822320307239519846454) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1044925282631090212) (lf 16577781959) (lf 16577781959)) (lf 3178821)))) (node (node (node (node (lf 155659) (lf 3539279) (lf 155659) (lf 155659)) (node (lf 6936768500368374268044) (lf 1135006070465789968) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012041) (lf 9298239977124063477814) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234301610) (lf 1107982274484158512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 8855247890182446678046) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 1135030259721961550) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507192107241) (lf 7305586271203111387150) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080563207) (lf 819750800632234030) (lf 2080563207) (lf 2080563207)) (node (lf 4362543159) (lf 8855301941074556616748) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 1130504671606538262) (lf 1827037) (lf 1827037)) (node (lf 135256306679992) (lf 7674728322658879438870) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 125906229436549) (lf 123151745400899) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208975238779568176) (lf 8855446057362144362542) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 1130534364192292972) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 9076626843361478115376) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 1080969471201902608) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827885064449117683724) (lf 1008911876090347584) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 1062958372838277190) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 43431850270727) (lf 116553870237712) (lf 43431850270727) (lf 43431850270727)) (node (lf 64324987297813) (lf 9298023791147809767454) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 137999716253732) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 8560036925811680657422) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870386419851398) (lf 1008905279020490804) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 11584834534455200006170) (lf 8855401020266358947884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8389369941) (lf 1130538757407031332) (lf 8389369941) (lf 8389369941)) (node (lf 974943) (lf 7305703376888051138596) (lf 974943) (lf 974943))) (node (node (lf 1035923583015338118) (lf 1135024766928781398) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042086981) (lf 8265042163909842763828) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778560549) (lf 1044913188003184654) (lf 6778560549) (lf 6778560549)) (node (lf 3440943) (lf 8560226100085774745656) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781442908838841073806) (lf 123151745400848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523139655) (lf 9298077857433082495048) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 6493893502061884063756) (lf 7584210991) (lf 7584210991))) (node (node (lf 95668115988614) (lf 864780749256523806) (lf 95668115988614) (lf 95668115988614)) (node (lf 9002857885867424759972) (lf 8265096195010743402526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1130481581190922252) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 7231862348601457147924) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551816850382935736334) (lf 105558351282211) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074925) (lf 8264961095818015064110) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 1130534360165761072) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 8781532974780047196196) (lf 3219847) (lf 3219847))) (node (node (lf 1400875) (lf 954849988058529808) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 8855401024664405458996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 891795198718820374) (lf 7047274535) (lf 7047274535)) (lf 3391803))) (node (node (node (lf 13355901063) (lf 3309941) (lf 13355901063) (lf 13355901063)) (node (lf 3288702993) (lf 7822194193255813709854) (lf 3288702993) (lf 3288702993)) (node (lf 62128917192783) (lf 8265096220299510841420) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 6789194529629104635916) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013723795) (lf 1134996726899245086) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 7379508371979579588652) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150857) (lf 1130494775464869902) (lf 14430150857) (lf 14430150857)) (node (lf 16577880247) (lf 6493992586751244533782) (lf 16577880247) (lf 16577880247))) (node (node (lf 303139) (lf 109964249645128) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 918829986730311726) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 1130538759554515012) (lf 876645) (lf 876645)) (node (lf 3490065) (lf 9076861023945032040484) (lf 3490065) (lf 3490065))) (node (node (lf 59926403915789) (lf 918829986595848208) (lf 59926403915789) (lf 59926403915789)) (node (lf 1477237857281687620) (lf 7822338321638029361206) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1908841) (lf 828753600028540966) (lf 1908841) (lf 1908841)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 8707709974640019669132) (lf 100060793061392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 7896107289032050409536) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 1044936277747367992) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11610988683) (lf 86865915133968) (lf 11610988683) (lf 11610988683)) (node (lf 3691405331) (lf 7527091324072197799966) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353737) (lf 8855446078252865290324) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 9076473702282449567758) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 47832447049751) (lf 954870335063883822) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 9298059827641410191404) (lf 4362543157) (lf 4362543157)) (node (lf 1827027) (lf 1130531059885998102) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 9076689879462610255894) (lf 2072701) (lf 2072701))) (node (node (lf 1026919682161262724) (lf 138549404860494) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12953526449) (lf 7379517383576880857140) (lf 12953526449) (lf 12953526449)) (node (lf 1925315) (lf 828739306377379852) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 8781587024572645507120) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 131403519221931) (lf 963880277192015888) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323589) (lf 8265096213702441074752) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 1044949471886901328) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 25840603750411) (lf 131952334995472) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593222676) (lf 9298059819944828796958) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308438262509879364) (lf 138001058431032) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880243) (lf 8560081961807954444302) (lf 16577880243) (lf 16577880243))) (node (node (lf 153935386165268) (lf 1135006073083625524) (lf 153935386165268) (lf 153935386165268)) (node (lf 2056381) (lf 9298239971626505338924) (lf 2056381) (lf 2056381)) (node (lf 1843421) (lf 1130517866820010022) (lf 1843421) (lf 1843421)) (node (lf 1720439936224313406) (lf 7231952429390097743908) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3825524773) (lf 1135030262339436640) (lf 3825524773) (lf 3825524773)) (node (lf 97926681115941660810297348) (lf 7896125296833490157620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 1107963582786486286) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 8707908145663846449220) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4764852231) (lf 3195245) (lf 4764852231) (lf 4764852231)) (node (lf 1450033) (lf 1008922871206674448) (lf 1450033) (lf 1450033)) (node (lf 61028197523471) (lf 9298113886230101524552) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927727) (lf 6789077436038792790028) (lf 7449927727) (lf 7449927727))) (node (node (lf 44533509398541) (lf 918821190502998046) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424645268) (lf 8855401012569777553438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12617996332616565440534) (lf 1130500272888872972) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980549813) (lf 7674638249566820237332) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546511) (lf 963875884313002048) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 864786791201767470) (lf 12953559213) (lf 12953559213)) (node (lf 6375989279) (lf 1130517868027969592) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 8781541981979301953572) (lf 3449251) (lf 3449251))) (node (node (lf 7181033515) (lf 1134993975837704208) (lf 7181033515) (lf 7181033515)) (node (lf 127008023044231) (lf 9298239976024551850036) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 1071939183813967894) (lf 6912794663) (lf 6912794663)) (lf 3350935))) (node (node (node (lf 109960357789828) (lf 3309943) (lf 109960357789828) (lf 109960357789828)) (node (lf 4362477585) (lf 9297933719155262193694) (lf 4362477585) (lf 4362477585)) (node (lf 62127843418185) (lf 8855401037858544992332) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913457) (lf 9076590794773249785868) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3556941843) (lf 878297596391964716) (lf 3556941843) (lf 3556941843)) (node (lf 100617327796375) (lf 8264952087519248678956) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843413) (lf 1130511268139532302) (lf 1843413) (lf 1843413)) (node (lf 135805189939383) (lf 7674584207470803320854) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 1080973874818842696) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 9298077843139431333934) (lf 516151) (lf 516151)) (node (lf 942183) (lf 1130534361642156102) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 7674638259462424887334) (lf 3408153) (lf 3408153))) (node (node (lf 90673421238059478307651596) (lf 1008901980485435408) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027399367) (lf 9298077847537477845046) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404873) (lf 1044926382142717990) (lf 132506789404873) (lf 132506789404873)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 26941189349391) (lf 1080963973643681808) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388921925) (lf 918839882334961728) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824881924623630630956) (lf 936856483760046148) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13758472325) (lf 98966985670672) (lf 13758472325) (lf 13758472325)) (node (lf 16308936883) (lf 9297978755151535980574) (lf 16308936883) (lf 16308936883)) (node (lf 1080987069898653896) (lf 9298167937122211463254) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507057660081) (lf 7231862345302922264590) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100615985488007) (lf 1080971124630487086) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416639157) (lf 963864884029276204) (lf 12416639157) (lf 12416639157)) (node (lf 2056403) (lf 1130500274499485732) (lf 2056403) (lf 2056403)) (node (lf 139104664527069) (lf 6494001601647080685604) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691307015) (lf 1008922871206674499) (lf 3691307015) (lf 3691307015)) (node (lf 614467) (lf 9297978767246163886132) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1062926487001071628) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506473) (lf 9076870037741356564528) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10000343173) (lf 3473761) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 112155421147152) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306960629957) (lf 8855401031261475225664) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 1107999866670202960) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 81605370723237347941498886) (lf 138546787147792) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702322573461) (lf 8265060166213724373022) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544308438262509764628) (lf 138001997955142) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329415253) (lf 8560117990604973473806) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 221203) (lf 963877534855512118) (lf 221203) (lf 221203)) (node (lf 1466539) (lf 8264952088618760306734) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 1130538757541249062) (lf 16980353229) (lf 16980353229)) (node (lf 925793) (lf 8707691955289546227748) (lf 925793) (lf 925793))) (node (node (lf 7046897703) (lf 1135039060579942512) (lf 7046897703) (lf 7046897703)) (node (lf 125908377247941) (lf 963869282075787316) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 936830095480979476) (lf 16443547845) (lf 16443547845)) (node (lf 3506485) (lf 8707908152260916215888) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9597689991) (lf 3244399) (lf 9597689991) (lf 9597689991)) (node (lf 62125695688749) (lf 1080981565829988368) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 9298167929425630068808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058031) (lf 7305649320498383061004) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1225023082331250702) (lf 963859941058854942) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 65424767508503) (lf 9298239963929923944478) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134423) (lf 1130517865075179532) (lf 14430134423) (lf 14430134423)) (node (lf 9298262528114529304756) (lf 7674728321559367811092) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14966579343) (lf 1008913531800387648) (lf 14966579343) (lf 14966579343)) (node (lf 1548469) (lf 8855301942174068244526) (lf 1548469) (lf 1548469)) (node (lf 123160269340830) (lf 1130538758749208632) (lf 123160269340830) (lf 123160269340830)) (node (lf 3195149) (lf 8707800041680603316260) (lf 3195149) (lf 3195149))) (node (node (lf 11745452171) (lf 918828887084204048) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 7822284278442500816950) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 792723703497883684) (lf 15638257831) (lf 15638257831)) (lf 3473729))) (node (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849709) (lf 7895990176750040891422) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 9298239989218691383372) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 8781587004781436207116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 117110136283283) (lf 918841537910636588) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 8264961094718503436332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1130533258372415502) (lf 778333) (lf 778333)) (node (lf 16577896633) (lf 6789149499130388987926) (lf 16577896633) (lf 16577896633))) (node (node (lf 1351717) (lf 963882476215304259) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 1080959575597367342) (lf 12953575607) (lf 12953575607)) (node (lf 942147) (lf 1130533262801600592) (lf 942147) (lf 942147)) (node (lf 3522841) (lf 8560118003799113007142) (lf 3522841) (lf 3522841))) (node (node (lf 95119232770189) (lf 864790088797028368) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 8265096208204882935862) (lf 14027399365) (lf 14027399365)) (node (lf 16175145161) (lf 1107976776926019622) (lf 16175145161) (lf 16175145161)) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 963869282075574288) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 9298122883533751631926) (lf 15638077641) (lf 15638077641)) (node (lf 15906726091) (lf 1044931879700856880) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 1080969475564880044) (lf 7527082316872943042590) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 101553901350691461298487368) (lf 1080981565829988430) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7584161841) (lf 6051207674188580175886) (lf 7584161841) (lf 7584161841))) (node (node (lf 1237015) (lf 1135001675037114412) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1130531059751780372) (lf 680011) (lf 680011)) (node (lf 16443580601) (lf 7305739397988488773654) (lf 16443580601) (lf 16443580601))) (node (node (lf 99517413499013) (lf 116561319460942) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819226783) (lf 8265105211006091182126) (lf 12819226783) (lf 12819226783)) (node (lf 1876163) (lf 1130534363923857512) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 7674674293757002055728) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 91276186993368266130636814) (lf 954868679756480528) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59929625468997) (lf 9298077853035035983936) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057873101) (lf 1107993269600436292) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 25839664226315) (lf 112163272884240) (lf 25839664226315) (lf 25839664226315)) (node (lf 1482805) (lf 7896071241543333707806) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 137998239858702) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 9076536752677232869390) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 963857191810515078) (lf 900827139937992756) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 499755) (lf 8855392013067104190508) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 1130531060825522212) (lf 6510321741) (lf 6510321741)) (node (lf 1139548160517701820) (lf 8560036937906308562980) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 127005875298439) (lf 1008923977362178134) (lf 127005875298439) (lf 127005875298439)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 828740405889007630) (lf 7315693637) (lf 7315693637)) (node (lf 3506477) (lf 9076680890955053170744) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 11074183301) (lf 11074183301)) (node (lf 131404458745999) (lf 1135019264605519888) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854109071898132620) (lf 918844280381472840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298226494919463764140) (lf 1108015259832991852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 86871016292486) (lf 810737553727979550) (lf 86871016292486) (lf 86871016292486)) (node (lf 103915996881045) (lf 1080950779504345118) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330671253) (lf 138004682309742) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724936101522781798452) (lf 9076861011850404134926) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1810621) (lf 900825483422752832) (lf 1810621) (lf 1810621)) (node (lf 4362575925) (lf 819750794927980590) (lf 4362575925) (lf 4362575925)) (node (lf 6510338127) (lf 1130517867491098672) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 7674728330355460833316) (lf 3162371) (lf 3162371))) (node (node (lf 1333096279248781348) (lf 900806791724777488) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 8412670172895966150788) (lf 8855392017465150701620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 792716006916489238) (lf 7449944167) (lf 7449944167)) (node (lf 3506487) (lf 9076861061328427384936) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 6420241643651337650206) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523155985) (lf 1080976068271784012) (lf 44535523155985) (lf 44535523155985)) (node (lf 131407344877742) (lf 9076536751577721241612) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 1080953531370700830) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 8855220876281263800364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1130538755796418572) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 8560226080294565445652) (lf 7986667575) (lf 7986667575))) (node (node (lf 15101075615) (lf 1135012667535679552) (lf 15101075615) (lf 15101075615)) (node (lf 1564735) (lf 8265042160611307880494) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 1130533261996294212) (lf 1843421) (lf 1843421)) (node (lf 3408145) (lf 8781695104366632828964) (lf 3408145) (lf 3408145))) (node (node (lf 26941055082509) (lf 1135001672419213328) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874311) (lf 7896107283534492270646) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1062939681140604964) (lf 16577781927) (lf 16577781927)) (lf 3195205)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 864791188308672528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 7527172407557188288576) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1941613) (lf 882806691161735224) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3473791) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 9297969747952281223198) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 1135039055815114830) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 132507192107217) (lf 7674521152677973508110) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691241495) (lf 864786796906020910) (lf 3691241495) (lf 3691241495)) (node (lf 4362543159) (lf 9298023798844391161900) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 1130511268676403222) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 8560172038198548529174) (lf 2072827) (lf 2072827))) (node (node (lf 810742502000967812) (lf 123158389325902) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575609) (lf 9298167915131978907694) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1130538762238869612) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 9076689893756261417008) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 1135012667535654928) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947084) (lf 1080969471202017344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 1071965572093034566) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603766799) (lf 123156241842192) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 900806792127774750) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8929188018558074372242) (lf 137999850471462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 6789194530728616263694) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393685) (lf 1008913530995081268) (lf 3825393685) (lf 3825393685)) (node (lf 1564861) (lf 9298122878036193493036) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1130500274633703462) (lf 8389369933) (lf 8389369933)) (node (lf 974911) (lf 7674638258362913259556) (lf 974911) (lf 974911))) (node (node (lf 1035927981061849222) (lf 1080987066810892384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412128261) (lf 8855337974269622157364) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906709733) (lf 1062927586512699406) (lf 15906709733) (lf 15906709733)) (node (lf 3457327) (lf 9076861034940148318264) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651726) (lf 131948912164880) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028331806791) (lf 1080973869248528456) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856700463) (lf 6789041407241773760524) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854093) (lf 864777994370547742) (lf 26939175854093) (lf 26939175854093)) (node (lf 9002857885867424759956) (lf 8855392005370522796062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426781003847) (lf 1130484879725854732) (lf 65426781003847) (lf 65426781003847)) (node (lf 134706483601589) (lf 7305649324896429572116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960965571011592206) (lf 105564055650368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 9297978763947629002798) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1130538758212337712) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 7674737337554715590692) (lf 3293443) (lf 3293443))) (node (node (lf 3154485291) (lf 963857187447488528) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 936831194992607254) (lf 7449927751) (lf 7449927751)) (lf 3440955))) (node (node (node (lf 13356032135) (lf 3162487) (lf 13356032135) (lf 13356032135)) (node (lf 35737416605713) (lf 7895981169550786134046) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750412305) (lf 8855392030659290234956) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946225) (lf 7305703363693911605260) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161207443) (lf 1134993975838007326) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 7527082324569524437036) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761493) (lf 792711602964226062) (lf 1761493) (lf 1761493)) (node (lf 16577781975) (lf 6789140491931134230550) (lf 16577781975) (lf 16577781975))) (node (node (lf 319523) (lf 1008916274136809539) (lf 319523) (lf 319523)) (node (lf 532543) (lf 7822338317239982850094) (lf 532543) (lf 532543)) (node (lf 827459) (lf 1130517868967493702) (lf 827459) (lf 827459)) (node (lf 3522833) (lf 6789194543922755797030) (lf 3522833) (lf 3522833))) (node (node (lf 90671650296583557193433100) (lf 95662746484752) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1477237857751474244) (lf 7896125297933001785398) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 7047258185) (lf 882796795557085222) (lf 7047258185) (lf 7047258185)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 8707709976289488437388) (lf 954863182198259728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 8265042170506912530496) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 1071957875511640120) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758472331) (lf 94568939094032) (lf 13758472331) (lf 13758472331)) (node (lf 7717969971) (lf 819741998834958366) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734856) (lf 9298167936022699835476) (lf 123159329734856) (lf 123159329734856)) (node (lf 132507191877809) (lf 6125057700878335901710) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 100615985488019) (lf 1008901984982138926) (lf 100615985488019) (lf 100615985488019)) (node (lf 466997) (lf 7822338316140471222316) (lf 466997) (lf 466997)) (node (lf 1827019) (lf 1130534358420930582) (lf 1827019) (lf 1827019)) (node (lf 8389566573) (lf 8560226081394077073430) (lf 8389566573) (lf 8389566573))) (node (node (lf 8412526040113556504708) (lf 138546787237955) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 7527091336166825705524) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 891789701160681484) (lf 1925283) (lf 1925283)) (node (lf 3375401) (lf 9076734929752535203888) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 105015240155303) (lf 1008916274136809488) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 8855392024062220468288) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 1062963870396416080) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863667727) (lf 131948912074768) (lf 43433863667727) (lf 43433863667727)) (node (lf 101716973740197) (lf 918821190637289502) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200348022960848916) (lf 107761266884635) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16309182643) (lf 8781442890692871716878) (lf 16309182643) (lf 16309182643))) (node (node (lf 18790940694) (lf 1135014320561684532) (lf 18790940694) (lf 18790940694)) (node (lf 1564851) (lf 7084360467899201519662) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 1130531060959739942) (lf 14832804045) (lf 14832804045)) (node (lf 1024113) (lf 7305739405685070168100) (lf 1024113) (lf 1024113))) (node (node (lf 7046750245) (lf 1135030259721961539) (lf 7046750245) (lf 7046750245)) (node (lf 117111747322053) (lf 8265060178308352278580) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 828743704423890964) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 9076861041537218084932) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 2617434119) (lf 2617434119)) (node (lf 3288719405) (lf 1080980466318344208) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 8265105225299742343240) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 6493992581253686394892) (lf 7449731119) (lf 7449731119))) (node (node (lf 1225005488064806924) (lf 89620801503262) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 1499191) (lf 9298122870339612098590) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672278) (lf 1130504670935449612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 7231952420594004721684) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095703) (lf 963877535526600768) (lf 12819095703) (lf 12819095703)) (node (lf 1581245) (lf 7822284274044454305838) (lf 1581245) (lf 1581245)) (node (lf 778271) (lf 1130531062167699512) (lf 778271) (lf 778271)) (node (lf 3482023) (lf 9002902910864219226148) (lf 3482023) (lf 3482023))) (node (node (lf 11745468587) (lf 783720896249823248) (lf 11745468587) (lf 11745468587)) (node (lf 1035945575462789314) (lf 7379562420672666271798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 1098960781578240022) (lf 16040927463) (lf 16040927463)) (lf 3375425))) (node (node (node (lf 109960357789828) (lf 3449251) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583834161) (lf 7084333437505344225310) (lf 7583834161) (lf 7583834161)) (node (lf 44535388905489) (lf 9298122895628379537484) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584210993) (lf 7231952416195958210572) (lf 7584210993) (lf 7584210993))) (node (node (lf 3556941829) (lf 819749701120606252) (lf 3556941829) (lf 3556941829)) (node (lf 135801968320663) (lf 8855247897879028072492) (lf 135801968320663) (lf 135801968320663)) (node (lf 1745097) (lf 1130512367651176462) (lf 1745097) (lf 1745097)) (node (lf 1112522164304265398) (lf 8560027923010472411158) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1368227) (lf 1135017070347386952) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 954858784151945262) (lf 4228243487) (lf 4228243487)) (node (lf 843843) (lf 1130537660177088582) (lf 843843) (lf 843843)) (node (lf 3424537) (lf 8560081975002093977638) (lf 3424537) (lf 3424537))) (node (node (lf 90673421238059478307602444) (lf 1080959575597105168) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 1008906378532208694) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 1062940780652232742) (lf 15638257865) (lf 15638257865)) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 1135007169977434128) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551710789) (lf 7822338327135587500096) (lf 59928551710789) (lf 59928551710789)) (node (lf 110016382146554406048989228) (lf 1044942874817134660) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112711552835717) (lf 100066497314832) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 7379562407478526738462) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 9298239994716249522262) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 7305649321597894688782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 118208171532423) (lf 1135002774548742190) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526455) (lf 1008900880974069804) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 1130504672546062372) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 6789149506826970382372) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88859811120685952352403462) (lf 1008922877850550356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 7379562419573154644020) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 675618018558132238) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 7305793459875714990136) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 131403384971431) (lf 954875276826345488) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 9298122889031309770816) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127393965) (lf 1062977064535949416) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 81605370723245044590043142) (lf 138551552344080) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103916265447589) (lf 8855355976573503766558) (lf 103916265447589) (lf 103916265447589)) (node (lf 117112149942421) (lf 114358336749595) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727329415221) (lf 8781478919489890746382) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220749) (lf 1008906383028650038) (lf 1220749) (lf 1220749)) (node (lf 2056371) (lf 8855247898978539700270) (lf 2056371) (lf 2056371)) (node (lf 1810637) (lf 828759092217905179) (lf 1810637) (lf 1810637)) (node (lf 925761) (lf 8781478931584518651940) (lf 925761) (lf 925761))) (node (node (lf 3825606693) (lf 774706000279355408) (lf 3825606693) (lf 3825606693)) (node (lf 8412670172896167502018) (lf 1008905279020580916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1044916486538067988) (lf 16443547813) (lf 16443547813)) (node (lf 3522869) (lf 8781695128555888640080) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 4362477615) (lf 1135024762163740688) (lf 4362477615) (lf 4362477615)) (node (lf 1712209) (lf 9298239987019668127816) (lf 1712209) (lf 1712209)) (node (lf 131957436268774) (lf 7674584201973245181964) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1225023082331250700) (lf 963877533244899358) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 65424633258007) (lf 7084333445201925619756) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038151) (lf 1130531059214909452) (lf 14967038151) (lf 14967038151)) (node (lf 2023543) (lf 8560172037099036901396) (lf 2023543) (lf 2023543))) (node (node (lf 14966841503) (lf 1080969474624847936) (lf 14966841503) (lf 14966841503)) (node (lf 16980091061) (lf 9298023799943902789678) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 891820483057057819) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 8781587017975575740452) (lf 3244301) (lf 3244301))) (node (node (lf 15772016811) (lf 954857684640038928) (lf 15772016811) (lf 15772016811)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 828752500516913188) (lf 16577847527) (lf 16577847527)) (lf 3506497))) (node (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607919) (lf 8264925058224903012382) (lf 132504104607919) (lf 132504104607919)) (node (lf 62128917192777) (lf 963886874261880910) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129722695729) (lf 9076734909961325903884) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925125) (lf 1008900885470511148) (lf 12147925125) (lf 12147925125)) (node (lf 9076626847213796245654) (lf 9297978762848117375020) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 1130534357884059662) (lf 761939) (lf 761939)) (node (lf 2023657) (lf 9076545764274534137878) (lf 2023657) (lf 2023657))) (node (node (lf 3557138469) (lf 1008918473160097859) (lf 3557138469) (lf 3557138469)) (node (lf 12953575599) (lf 1135002771931119662) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 1130534362313244752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 7674737338654227218470) (lf 3359007) (lf 3359007))) (node (node (lf 130303739125925) (lf 900818886352863248) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912455598217) (lf 8855392018564662329398) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 828759097586679856) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440973))))) (node (node (node (node (node (lf 286725) (lf 3440975) (lf 286725) (lf 286725)) (node (lf 130304812884133) (lf 1008905279020367888) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399305) (lf 8855446061760190873654) (lf 14027399305) (lf 14027399305)) (node (lf 15906726059) (lf 1062946278210371632) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740152582155) (lf 3359103) (lf 24740152582155) (lf 24740152582155)) (node (lf 131954281685166) (lf 7896017198347805163550) (lf 131954281685166) (lf 131954281685166)) (node (lf 101553901283135817486237712) (lf 1135024762163740750) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129454063665) (lf 6124994650483552600078) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080563219) (lf 1135014320024813612) (lf 2080563219) (lf 2080563219)) (node (lf 3825655861) (lf 7896071249239915102252) (lf 3825655861) (lf 3825655861)) (node (lf 679963) (lf 1130533258775068692) (lf 679963) (lf 679963)) (node (lf 2007225) (lf 7674674279463350894614) (lf 2007225) (lf 2007225))) (node (node (lf 125906229502117) (lf 117658683621454) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581121) (lf 8855401021365870575662) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1130537662458789992) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 8560118009296671146032) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 91277957943850287122169894) (lf 963875879145439248) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 954868679756595264) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 936857583271673926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43431850270731) (lf 5234778128) (lf 43431850270731) (lf 43431850270731)) (node (lf 29140480991253) (lf 8265006123018195828766) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309215443) (lf 137998642511892) (lf 16309215443) (lf 16309215443)) (node (lf 1085498367650955440) (lf 6494001589552452780046) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 963870386419851410) (lf 918833285130903604) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 516147) (lf 9298113870836938735660) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1130533259848810532) (lf 8389402717) (lf 8389402717)) (node (lf 9335178535360133824700) (lf 6789194542823244169252) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 819750800901554310) (lf 1135024764781297750) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1613893) (lf 8855301945472603127860) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 891790800672309262) (lf 7315693605) (lf 7315693605)) (node (lf 3359023) (lf 7674737348549831868472) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 116553870327824) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1108016359344619630) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 819744752982736926) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322458773) (lf 1134993975838097438) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 138005084962932) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 6051207677487115059220) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 120958896734348) (lf 900827140743299136) (lf 120958896734348) (lf 120958896734348)) (node (lf 4362575917) (lf 7822239238048180518958) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 1130531061630828592) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 8560172045895129923620) (lf 3187075) (lf 3187075))) (node (node (lf 1333122668064800806) (lf 918821190502694928) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 1630279) (lf 9298113875234985246772) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 828744803935518742) (lf 7986815079) (lf 7986815079)) (node (lf 3522871) (lf 9076870070726705397868) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355835527) (lf 3228021) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 6641602572536254922782) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412361) (lf 1135019264605536332) (lf 53331750412361) (lf 53331750412361)) (node (lf 1974385) (lf 6494001588452941152268) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 1080950779504255006) (lf 12013707411) (lf 12013707411)) (node (lf 93696104703966975552176150) (lf 9297942734051098345516) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13798700558169410289718) (lf 9076861015148939018260) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1843393) (lf 1135014321366990912) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 8855337970971087274030) (lf 4362592311) (lf 4362592311)) (node (lf 1843409) (lf 1130534361507938372) (lf 1843409) (lf 1843409)) (node (lf 3440913) (lf 9003056033251550101540) (lf 3440913) (lf 3440913))) (node (node (lf 59926672416805) (lf 864786790262095888) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 8265042165009354391606) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 1098968478159634468) (lf 15503777959) (lf 15503777959)) (lf 3227973)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 8707655931444491223180) (lf 900819985864507408) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663051) (lf 900825483825446976) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 891813890416492600) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000834017446539126980612) (lf 3506559) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557187603) (lf 7084369466302363254814) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579145) (lf 8265105231896812109908) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107185) (lf 8559964868217642598414) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838725143) (lf 900827139535339566) (lf 5838725143) (lf 5838725143)) (node (lf 466999) (lf 8265042159511796252716) (lf 466999) (lf 466999)) (node (lf 1810635) (lf 1130512368188047382) (lf 1810635) (lf 1810635)) (node (lf 2056435) (lf 7674737329858134196246) (lf 2056435) (lf 2056435))) (node (node (lf 1026919682631049378) (lf 131948912164931) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12953575601) (lf 9298239972726016966702) (lf 12953575601) (lf 12953575601)) (node (lf 1892515) (lf 639588122027474956) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 8560226095687728234544) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 97318524510375) (lf 918844280247222288) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 1135012667535769664) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 1098987169857306694) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 43432789811215) (lf 123151745310736) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 8265042151815214858270) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 96766150443035) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 7231916388498450808846) (lf 16443662515) (lf 16443662515))) (node (node (lf 153935386165268) (lf 1080962877555081268) (lf 153935386165268) (lf 153935386165268)) (node (lf 1548467) (lf 8855446056262632734764) (lf 1548467) (lf 1548467)) (node (lf 15101305037) (lf 1130511269750145062) (lf 15101305037) (lf 15101305037)) (node (lf 7986864223) (lf 8560081973902582349860) (lf 7986864223) (lf 7986864223))) (node (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 9298059832039456702516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443580645) (lf 1071934785767456782) (lf 16443580645) (lf 16443580645)) (node (lf 3506479) (lf 7674737355146901635140) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715618958) (lf 138546787237904) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535523106831) (lf 1135017065582280776) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449960527) (lf 6051198665889813790732) (lf 7449960527) (lf 7449960527))) (node (node (lf 44531361898509) (lf 878307491057238046) (lf 44531361898509) (lf 44531361898509)) (node (lf 9002839869819446395028) (lf 9298113863140357341214) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65427317907479) (lf 1130493675819008012) (lf 65427317907479) (lf 65427317907479)) (node (lf 16980549861) (lf 7674584206371291693076) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399830) (lf 105558351306816) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107757) (lf 7379562416274619760686) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1130511270958104632) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 8560181053094384680996) (lf 3318163) (lf 3318163))) (node (node (lf 3020251147) (lf 1008893184392282128) (lf 3020251147) (lf 3020251147)) (node (lf 127008023060679) (lf 8855446060660679245876) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 1044917586049695766) (lf 7986798663) (lf 7986798663)) (lf 3506491))) (node (node (node (lf 9195012228) (lf 3211639) (lf 9195012228) (lf 9195012228)) (node (lf 62126769446957) (lf 8264916051025648255006) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434513) (lf 9298113888429124780108) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584211049) (lf 7674638245168773726220) (lf 7584211049) (lf 7584211049))) (node (node (lf 945853788350218387) (lf 1135014319085289502) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 101717107859607) (lf 7822230229749414133804) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843415) (lf 1130500273023090702) (lf 1843415) (lf 1843415)) (node (lf 16577781943) (lf 7231862349700968775702) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 1008916280780783688) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 8265060175009817395246) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 1130531063107223622) (lf 827427) (lf 827427)) (node (lf 3522835) (lf 7231916401692590342182) (lf 3522835) (lf 3522835))) (node (node (lf 90673421238059478307651620) (lf 954858784151683088) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614661) (lf 8265060179407863906358) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040712) (lf 891803994811842598) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 963870381587218448) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 8855337980866691924032) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 1107986672530669624) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 95668450738192) (lf 112711552835723) (lf 112711552835723)) (node (lf 12282405043) (lf 8264961087021922041886) (lf 12282405043) (lf 12282405043)) (node (lf 131956429430988) (lf 9298239993616737894484) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507057856721) (lf 6493992582353198022670) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118208171532435) (lf 1008913530592428078) (lf 118208171532435) (lf 118208171532435)) (node (lf 532537) (lf 8265060173910305767468) (lf 532537) (lf 532537)) (node (lf 2056415) (lf 1130494776941264932) (lf 2056415) (lf 2056415)) (node (lf 68727329366077) (lf 9076734915458884042774) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1368103) (lf 138551552344142) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 936825697434468364) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 8707908134668730171440) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 97318524477583) (lf 1080973869248479248) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 9298113881832055013440) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057627309) (lf 1071971069651173456) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 81604190059559036492267526) (lf 131954482479120) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 134702591025331) (lf 7822338308443889827870) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308438262509879316) (lf 138001863737412) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9224480056519836713138) (lf 9076590795872761413646) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18790940692) (lf 864791194952532022) (lf 18790940692) (lf 18790940692)) (node (lf 1564843) (lf 7379508373079091216430) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 1130533259983028262) (lf 16980353237) (lf 16980353237)) (node (lf 1024097) (lf 7674674287159932289060) (lf 1024097) (lf 1024097))) (node (node (lf 3825606695) (lf 1135030264486920288) (lf 3825606695) (lf 3825606695)) (node (lf 125907840344261) (lf 8855355988668131672116) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 882786899952435220) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 8560226107782356140102) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 4764917767) (lf 4764917767)) (node (lf 35737416622125) (lf 1135023662652096528) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 9298122893429356281928) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110620845065368920025317422) (lf 6789140486433576091660) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1225023080250851340) (lf 107212987547678) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772698647) (lf 8855446048566051340318) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038389123694614) (lf 1130511268005314572) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443416757) (lf 8781478922788425629716) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966579351) (lf 1008911880586788928) (lf 14966579351) (lf 14966579351)) (node (lf 16980123837) (lf 7896071250339426730030) (lf 16980123837) (lf 16980123837)) (node (lf 15101321375) (lf 1130534360702631992) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 9076689887159191650340) (lf 3514795) (lf 3514795))) (node (node (lf 11611234443) (lf 864785690750451728) (lf 11611234443) (lf 11611234443)) (node (lf 963880284776317062) (lf 7527136373262611120182) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 1107967980832997398) (lf 16577798375) (lf 16577798375)) (lf 3408193))) (node (node (node (lf 13422895238) (lf 3187075) (lf 13422895238) (lf 13422895238)) (node (lf 7583703057) (lf 7379481342685233922078) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192781) (lf 8855446073854818779212) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 8560117989505461846028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704687637) (lf 864785697394393132) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 9297969755648862617644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843401) (lf 1130517865209397262) (lf 1843401) (lf 1843401)) (node (lf 16577896681) (lf 8707601875600417259542) (lf 16577896681) (lf 16577896681))) (node (node (lf 1400995) (lf 112163272900684) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 963865983540903982) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1130538759688732742) (lf 942187) (lf 942187)) (node (lf 3473689) (lf 9076590809066900946982) (lf 3473689) (lf 3473689))) (node (node (lf 97318390292645) (lf 1135002771930857488) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638012103) (lf 1080963973643878454) (lf 15638012103) (lf 15638012103)) (node (lf 16175145189) (lf 1071947979906990118) (lf 16175145189) (lf 16175145189)) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 900825483422728208) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162629) (lf 7896125303430559924288) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630434348) (lf 1062957273326649412) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13758734477) (lf 105564055535632) (lf 13758734477) (lf 13758734477)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 9298240000213807661152) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367919587536) (lf 7674584203072756809742) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118209782210711) (lf 1135014320159031342) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 1080958476085739564) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967398977738) (lf 1130511269615927332) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1139548161054703836) (lf 7231871364596804927524) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 100617059360903) (lf 1080980466318344259) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 7527136372163099492404) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 738668413341433870) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 7674728341350577111096) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 963882476215304208) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 8855446067257749012544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 1071984263790706792) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 96217938911371) (lf 774708756708950046) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973625493) (lf 9298077834343338311710) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443416773) (lf 138002669043792) (lf 16443416773) (lf 16443416773)) (node (lf 68727329300533) (lf 9076689875064563744782) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1548437) (lf 1135007172595253302) (lf 1548437) (lf 1548437)) (node (lf 2056363) (lf 9297969756748374245422) (lf 2056363) (lf 2056363)) (node (lf 2072797) (lf 1130504673351368752) (lf 2072797) (lf 2072797)) (node (lf 794689) (lf 9002839860469435924516) (lf 794689) (lf 794689))) (node (node (lf 7046832165) (lf 810734797835190288) (lf 7046832165) (lf 7046832165)) (node (lf 7822338331541218279556) (lf 1080962874132250676) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 1098959682066612244) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 8781713142954398154832) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 11208302727) (lf 11208302727)) (node (lf 3288719377) (lf 1080987063388209168) (lf 3288719377) (lf 3288719377)) (node (lf 44535523156041) (lf 954875276826361932) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080995317913796782) (lf 8560027917512914272268) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1204243) (lf 1008895937332641822) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 783720898397323308) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 1130533258238197772) (lf 16577650887) (lf 16577650887)) (node (lf 7986896983) (lf 9076680871163843870740) (lf 7986896983) (lf 7986896983))) (node (node (lf 999903581552427150) (lf 1080969471201927232) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548461) (lf 7527172397661583638574) (lf 1548461) (lf 1548461)) (node (lf 6510321745) (lf 1130512371275055172) (lf 6510321745) (lf 6510321745)) (node (lf 3162383) (lf 9002947946860493013028) (lf 3162383) (lf 3162383))) (node (node (lf 8633859947400709554314) (lf 963864884028997648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646665) (lf 8855301946572114755638) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 891802895300214820) (lf 16040911047) (lf 16040911047)) (lf 3522881))) (node (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 8855220868584682405918) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750363153) (lf 1008922871206674510) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584194641) (lf 8707908114877520871436) (lf 7584194641) (lf 7584194641))) (node (node (lf 14295408773) (lf 1008900880973979692) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 7379562415175108132908) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 1130538755930636302) (lf 761931) (lf 761931)) (node (lf 16577798329) (lf 6789194535126662774806) (lf 16577798329) (lf 16577798329))) (node (node (lf 3020201989) (lf 1008918479804039244) (lf 3020201989) (lf 3020201989)) (node (lf 12953575583) (lf 8265096203806836424750) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 1130537660848177232) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 8560226090190170095654) (lf 3408159) (lf 3408159))) (node (node (lf 130303739125901) (lf 918833285130780688) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638012101) (lf 9298113876334496874550) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 882802293115224112) (lf 7449976939) (lf 7449976939)) (lf 3457357))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 1080962874132037648) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035209) (lf 9298167919530025418806) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 1098975075229401136) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582149) (lf 3383707) (lf 24740152582149) (lf 24740152582149)) (node (lf 131954281685164) (lf 8264952079822667284510) (lf 131954281685164) (lf 131954281685164)) (node (lf 101553901350691461298487312) (lf 1080987063388209230) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7583965233) (lf 6789077437138304417806) (lf 7583965233) (lf 7583965233))) (node (node (lf 5838659603) (lf 810743601377476654) (lf 5838659603) (lf 5838659603)) (node (lf 3825655861) (lf 8265006130714777223212) (lf 3825655861) (lf 3825655861)) (node (lf 12765570287955020955674) (lf 1130494776001740822) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 1908921) (lf 7305793441184017317910) (lf 1908921) (lf 1908921))) (node (node (lf 125905692565637) (lf 117660831105102) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362543153) (lf 9298122879135705120814) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 1130538761970434152) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 8781478938181588418608) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 1008911876090232848) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 963875879145553984) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 1044943974328762438) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25839664226311) (lf 10939383824) (lf 25839664226311) (lf 25839664226311)) (node (lf 31339638464533) (lf 8855301933377975222302) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 137998776729622) (lf 14430134419) (lf 14430134419)) (node (lf 1085497268139327664) (lf 6789149494732342476814) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 963870385950048390) (lf 1008905283517022260) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 417835) (lf 8265105209906579554348) (lf 417835) (lf 417835)) (node (lf 6241820749) (lf 1130534359360454692) (lf 6241820749) (lf 6241820749)) (node (lf 974959) (lf 7231916400593078714404) (lf 974959) (lf 974959))) (node (node (lf 1035927981531652258) (lf 1135024762163740739) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 46734412161093) (lf 9298023803242437673012) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 936826796946096142) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 8560181064089500958776) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 117653516173328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898083468) (lf 8855355999663247949896) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211023) (lf 6051171644292049518604) (lf 7584211023) (lf 7584211023))) (node (node (lf 95668115988618) (lf 878301993499017246) (lf 95668115988618) (lf 95668115988618)) (node (lf 6936804533563976614036) (lf 7896161313535881281566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 138005219180662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549875) (lf 6493992585651732906004) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302559) (lf 918839882200670272) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 1130533260654116912) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 8707745998485074772004) (lf 3195139) (lf 3195139))) (node (node (lf 1333122668064800804) (lf 86866653331472) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 47834058006599) (lf 8265105214304626065460) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 882787999464062998) (lf 7047274567) (lf 7047274567)) (lf 3359035))) (node (node (node (lf 11208417415) (lf 3277173) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 7527046288075924013086) (lf 4362477613) (lf 4362477613)) (node (lf 44535523123217) (lf 7896161338824648720460) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856946281) (lf 8707610877302113878028) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161191059) (lf 1080971123556745246) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 7084360466799689891884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101255893) (lf 1130493675953225742) (lf 15101255893) (lf 15101255893)) (node (lf 16577880279) (lf 6125057705276382412822) (lf 16577880279) (lf 16577880279))) (node (node (lf 15033958558) (lf 918844288233209928) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 9298059828740921819182) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 1130537660042870852) (lf 843877) (lf 843877)) (node (lf 3457297) (lf 9076843009546522525732) (lf 3457297) (lf 3457297))) (node (node (lf 59926672416781) (lf 900815587817930768) (lf 59926672416781) (lf 59926672416781)) (node (lf 1477224663142154308) (lf 9298059833138968330294) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9076870068535266164902) (lf 792724803009511462) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488486540) (lf 918834384642424848) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 7822320312737077985344) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 936849886690279480) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121270128132100) (lf 89620801110032) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7717953587) (lf 7379517371482252951582) (lf 7717953587) (lf 7717953587)) (node (lf 132506252353741) (lf 8855401042256591503444) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 8781325797102559870990) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838921751) (lf 95668451000366) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 8855337969871575646252) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 1130517865746268182) (lf 2056413) (lf 2056413)) (node (lf 2056427) (lf 8560181045397803286550) (lf 2056427) (lf 2056427))) (node (node (lf 1026915284114751620) (lf 131954482479182) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12953559217) (lf 7084369478396991160372) (lf 12953559217) (lf 12953559217)) (node (lf 1990891) (lf 792710509358350348) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8707800048277673082928) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 97318524510351) (lf 109956397858832) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 7896161332227578953792) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 1107994369112064070) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 43433863553039) (lf 123158389325840) (lf 43433863553039) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 8855337962174994251806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 138000521560112) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 7674638246268285353998) (lf 16577880275) (lf 16577880275))) (node (node (lf 18790662164) (lf 1080962874132160564) (lf 18790662164) (lf 18790662164)) (node (lf 1548459) (lf 9298167914032467279916) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 1130512369261789222) (lf 16980386013) (lf 16980386013)) (node (lf 7986864191) (lf 8781442902787499622436) (lf 7986864191) (lf 7986864191))) (node (node (lf 3288653861) (lf 1135030259721961507) (lf 3288653861) (lf 3288653861)) (node (lf 97926681079912863791333380) (lf 7822338320538517733428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1098956383531728910) (lf 15638241477) (lf 15638241477)) (node (lf 3522863) (lf 8560181070686570725444) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3391851) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 963886874261880848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028331806735) (lf 8855392028460266979400) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960495) (lf 6051207673089068548108) (lf 7449960495) (lf 7449960495))) (node (node (lf 44533509398543) (lf 900806791725080606) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857884217955877012) (lf 8265105202209998159902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1130494775330652172) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549845) (lf 8560027921910960783380) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551960982613777399822) (lf 954868679756505152) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559221) (lf 7527136368864564609070) (lf 12953559221) (lf 12953559221)) (node (lf 778319) (lf 1130512370469748792) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 8707755005684329529380) (lf 3326211) (lf 3326211))) (node (node (lf 7181017131) (lf 1080950779503951888) (lf 7181017131) (lf 7181017131)) (node (lf 127007083520135) (lf 9298167918430513791028) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 1062931984559210518) (lf 7986798631) (lf 7986798631)) (lf 3522875))) (node (node (node (lf 109960357789828) (lf 3252619) (lf 109960357789828) (lf 109960357789828)) (node (lf 62125695672337) (lf 8855211861385427648542) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750395977) (lf 8265105227498765598796) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856913489) (lf 8560081960708442816524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1220629) (lf 783720904101576748) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 7896017206044386557996) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761481) (lf 1130504671069667342) (lf 1761481) (lf 1761481)) (node (lf 16577650871) (lf 7305649325995941199894) (lf 16577650871) (lf 16577650871))) (node (node (lf 417827) (lf 1080973869248479299) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 8855355985369596788782) (lf 4228309023) (lf 4228309023)) (node (lf 876647) (lf 1130533262130511942) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 7305703377987562766374) (lf 3375385) (lf 3375385))) (node (node (lf 90673421184014633310388236) (lf 963865983540641808) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490512069) (lf 8855355989767643299894) (lf 13490512069) (lf 13490512069)) (node (lf 16175145191) (lf 936839991085629478) (lf 16175145191) (lf 16175145191)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 1008906378532012048) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 9298059838636526469184) (lf 1679437) (lf 1679437)) (node (lf 110016824881924623630630988) (lf 891820487486259268) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11610988677) (lf 107214061027344) (lf 11610988677) (lf 11610988677)) (node (lf 12148170899) (lf 8855256897381701435422) (lf 12148170899) (lf 12148170899)) (node (lf 131956429430984) (lf 8855446079352376918102) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507057856689) (lf 6789140487533087719438) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 118209782145171) (lf 1080959579020197934) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288719541) (lf 9298077842039919706156) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 792723697592205339) (lf 1728715) (lf 1728715)) (node (lf 14020088509751603462204) (lf 9076861016248450646038) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 3691372583) (lf 963886874261880899) (lf 3691372583) (lf 3691372583)) (node (lf 581699) (lf 8855256909476329340980) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1044912088491556876) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 9076861030542101807152) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221927) (lf 1135017065582231568) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306155323533) (lf 8265105220901695832128) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 1098992667415445584) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370651179753903570950) (lf 138549404860432) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 99517816152213) (lf 7896125284738862252062) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 108860778528795) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 7674674275065304383502) (lf 2007157) (lf 2007157))) (node (node (lf 253979) (lf 963870386754863158) (lf 253979) (lf 253979)) (node (lf 2056383) (lf 7527082325669036064814) (lf 2056383) (lf 2056383)) (node (lf 1810645) (lf 1130537658029604902) (lf 1810645) (lf 1810645)) (node (lf 1024065) (lf 8560118002699601379364) (lf 1024065) (lf 1024065))) (node (node (lf 7046832167) (lf 1135039058432458864) (lf 7046832167) (lf 7046832167)) (node (lf 112713432342661) (lf 9298077846437966217268) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 891794099207192596) (lf 15906676901) (lf 15906676901)) (node (lf 3473717) (lf 9076861042636729712710) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 4765048839) (lf 4765048839)) (node (lf 26941189365777) (lf 1008923970718318608) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929432590) (lf 8855446071655795523656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192090799) (lf 7231862344203410636812) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10035389090457605750796) (lf 954849988058832926) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 65424767508519) (lf 9298167906335885885470) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134471) (lf 1130512367516958732) (lf 14430134471) (lf 14430134471)) (node (lf 139104664330421) (lf 7305793440084505690132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12819095695) (lf 1008911876090257472) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 1130537659237564472) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567))) (node (node (lf 15772000427) (lf 900814488306286608) (lf 15772000427) (lf 15772000427)) (node (lf 1035937878814244998) (lf 864791189248278582) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 747687707224096804) (lf 15638257863) (lf 15638257863)) (lf 3440961))) (node (node (node (lf 13422895236) (lf 3219847) (lf 13422895236) (lf 13422895236)) (node (lf 106114751783085) (lf 7822203200455068467230) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750395921) (lf 9298167931624653324364) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584194665) (lf 8707691942095406694412) (lf 7584194665) (lf 7584194665))) (node (node (lf 12147925139) (lf 900827139401121836) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 7527091331768779194412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159665344712) (lf 1130531059349127182) (lf 123159665344712) (lf 123159665344712)) (node (lf 2023669) (lf 6494001593950499291158) (lf 2023669) (lf 2023669))) (node (node (lf 1466531) (lf 954875276826345539) (lf 1466531) (lf 1466531)) (node (lf 516127) (lf 1008901980485697582) (lf 516127) (lf 516127)) (node (lf 876611) (lf 1130531063778312272) (lf 876611) (lf 876611)) (node (lf 3490073) (lf 7674674288259443916838) (lf 3490073) (lf 3490073))) (node (node (lf 130304007577771) (lf 819754091852234768) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512009) (lf 1135007169977630774) (lf 13490512009) (lf 13490512009)) (node (lf 132506789388489) (lf 1098969577671262246) (lf 132506789388489) (lf 132506789388489)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 918839882200645648) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535388872717) (lf 8265060184905422045248) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623227781164) (lf 1071964472581406788) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 918828891447050372) (lf 105557613084688) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308920467) (lf 864777995108745246) (lf 16308920467) (lf 16308920467)) (node (lf 5839151123) (lf 138002668584987) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919587504) (lf 8560027918612425900046) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782145159) (lf 819754099167117364) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 1135001672419491884) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 1130512369127571492) (lf 1810525) (lf 1810525)) (node (lf 1139548161054703804) (lf 7305658340891777351716) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127005875364007) (lf 1135023667417153620) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 864790089736650804) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 747675612596191246) (lf 7047258181) (lf 7047258181)) (node (lf 3440941) (lf 8560172056890246201400) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 131404458746023) (lf 1008918473160097808) (lf 131404458746023) (lf 131404458746023)) (node (lf 8117504253868195217548) (lf 9298167925027583557696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 1099005861554978920) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 774706001822973982) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025317) (lf 963857187447881758) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295802005) (lf 138004279656552) (lf 14295802005) (lf 14295802005)) (node (lf 68727329169461) (lf 8781587005880947834894) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1810581) (lf 1135014320695902262) (lf 1810581) (lf 1810581)) (node (lf 1126004373065187498) (lf 7084369475098456277038) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1826911) (lf 1130511270421233712) (lf 1826911) (lf 1826911)) (node (lf 8389402689) (lf 9076626836764408348708) (lf 8389402689) (lf 8389402689))) (node (node (lf 7046897701) (lf 819741997224149008) (lf 7046897701) (lf 7046897701)) (node (lf 8412634141899923931268) (lf 1135006070466002996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 738672811387944982) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408183) (lf 9076861048134287851600) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355786375) (lf 3482023) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 1135030259721961488) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412365) (lf 963882476215320652) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268718) (lf 8707601870102859120652) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1543675923) (lf 1008893184392585246) (lf 1543675923) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 7895990184446622285868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430036119) (lf 1130534357749841932) (lf 14430036119) (lf 14430036119)) (node (lf 7986798679) (lf 7674737328758622568468) (lf 7986798679) (lf 7986798679))) (node (node (lf 1581215) (lf 1080971125838446656) (lf 1581215) (lf 1581215)) (node (lf 16980091053) (lf 900815588220796974) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348688) (lf 1130517868833275972) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 9076734923155465437220) (lf 3244303) (lf 3244303))) (node (node (lf 1417261) (lf 1008900880973791248) (lf 1417261) (lf 1417261)) (node (lf 44535120453701) (lf 9298023804341949300790) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 936838891574001700) (lf 16040911015) (lf 16040911015)) (lf 3547567))) (node (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 105564995961004) (lf 9297942726354516951070) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843385361) (lf 1135023662652096590) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722499121) (lf 9076861010750892507148) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295670933) (lf 1008913530458210348) (lf 14295670933) (lf 14295670933)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761883) (lf 1130512368053829652) (lf 761883) (lf 761883)) (node (lf 2023609) (lf 7674638250666331865110) (lf 2023609) (lf 2023609))) (node (node (lf 6778363941) (lf 1080976073842098252) (lf 6778363941) (lf 6778363941)) (node (lf 12819292335) (lf 8855392014166615818286) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1130538760359821392) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 9076861025044543668262) (lf 3440927) (lf 3440927))) (node (node (lf 97318390243469) (lf 98961281417232) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 8265105215404137693238) (lf 13490495625) (lf 13490495625)) (node (lf 13355938164705535279146) (lf 891809492369981488) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p30189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x377c7ab86830cda3cac7ad823720b11f8e6ef90d91ebe01747ab8f4b0b8e0e5c1e582fd09923bc417687e2a1b7377c7ab859d0b3e3d748408f4282873cd40958ef11e96377c86d8f2b0fce01d47a184ef0285436e79a81c11ead436602e88128f231f443c850d7908243561c18166a1a3104c22141ab83564006174833e9eb301640374e5b80b234860368871801e0312434cf570b8e0e5c37f87051ebe3d7435484cf10e20bf23f3c03d07fe41221d8c6a90b3a171c1cb8035095e0ec43f38831109a21a42f687330d81181602d86048fc7377c302c127002201b21d7c17305e640020a1cddf00b601b40088015215a396c01a8f570b3e171c1cb8d210246049c1c0815502a20bc474e90d10fd61fbc43b88310fc621341d783b10bda105c21284ad095e19947ac8f5d0b6607dc2c786050c0603ac19f81430a3943460b990d1217606a42ef8f5aa13305cc17785e3034d204e0b99098898721f440944bb898612ea869c3950761434611a82371d3a42ec7ad4ff182e60bb47f85095a12a204a84cc5e32131433e0fe833ea19b01ac7fc50cb8f2215ec3e88846a1930f7403a485190ee2142863c5a7095e1b12862c1470245430e03a8dde8ebb21d43ae485990de2162860c1e70b46109485350918b5e424285fc1510245429600790a4a17b3d0c01e806ea12312fc84847c7910e1f1c194487185ba21c285dc5cb08a20f2285cc1731fe142de37782faa16b00e403750b386a208227abcddf07ae3d5a1e0c39d078142c605c875f0fd942be01c806ca15b00dc03650ab806e01ba438c7ef10e21b92854c4510ca9429e2fe861a9f9317f47e450a582a2030a851c6ad067d210e1c882848e3721dc421857a83ef18f4320871b03ed21c641888708e9b1d343f3486b90ea21aa850c04520dd427e3f786551062217284ec07b0189426e10e8654a1330bbc0d55091873a424284bc1db067d42460229090a12b21f441a855ea12705cc0d5509187fa0f02847cff30fd54236006801909820b0408050878fde421c2f6508b8a2610f2844c58f0cc5421e418884ca10b1fa4424508380d6400a840c5b9097a4142330c39d0cc10bf62e684cf07950bee17d833305f91d7e437875ea0ff003409143d3873e0f4a1ebc40900e90b4603283d6859b0b4419682cc9fe301ac7f84129806e01b400b809e824b04a400c8124a0fb05c401f818aa0f722043d0c85f0f4141e60e58226a0ef16f40c944bb8976147283ac37f05e941ce0718122a0e311b4240847918c141be0718100a0db03fc165506b80f60302834c07b013d3e3e7c78f910cce3e32216c37b08591f3e19487df0f9d419e17188890f8321cc3e0506589421ad2431c87710c5418e03d80c2a0c305d40ea8028a0bf006c2cc505d8ba20f261cb83c890cf0e5c02b83ca90b7216c433505b852a0cfa26cc1730bbe1662075c0eb09b212aa82cc5df00ba06a282bc7e9101540b600c902ca0ab074c122505390fe20564398814a0a30e741ff803d07811abe2cc870d0d5e1472827c169005e16840c0504d992e29642358c82a0970e541d747e990ea1fa2824c05b00dd411e1ca859f07ca0eba0fbc1f7067d01fe0e9807f01811b5e36b8720a08b11dc06b5043826e0dbc085814ca08304dc1b980b3029d40fe2fc848d0d4d10b60e98277049510a621484fd0859134e269903d8ea21dfa81dc73315a940e681c8c3d0e6630fa81cc73b0e6e3272391c5390e45002613d869e80070024001808b883e022a03bc171007616ec15f819080eb01dc0068074a06f016c03a4749808a0ef23a3c00b0e921d1a1edc06907b51dce41b84e390e61dca1edc39f09c617841ed50358b5e0eea819c5b10bf540c60b982ed035540be0b985d9035140b600f80c2a0570a7419f5029852a0bda813c04502010f561cf83d4a04b16d421c83ba8e9b1d34434502399f614723c3c787109540862de8047077d407e41887e6a03b0544090801f01811e1e43b878687ab137c1f883d4a037175c808501981ca0cfa80bc043058a0402803c151200d08ce119822d067d405628e83310289404e1cf83d4a0230e7c1eb5003873e400a807c7390e6a2cc27fec37b07251dee7fe877aa01b0514287833ea017114c804c7530f01401e061801f02414016300865aa00717941eb50018bc606aa0d6c17303593ffe07181209ffb221c4194ffb873e0f6a7fcc39f0bca0f6a7fbc1730bca06b23adc86f0eb5200e443880290a721bc42947bb8a5a10fa3abc7570f753fd638587229fe721dc3f14ff18bca06aa40ec85310de1f92403c88710391d4e3a98806904720d43cec87d0f39208641e88228ea31d444104fef86a23f727e4c57b1f921f827f6c7e310ee212a7f5c7b510e621fa7f4c1d3048d3f9e2c4858f0cb53f962be857f0cb53f8e17f8fe18672093a7efc17502ee0cfa7eec1d3041d09ce139827114693f6e385835f0c761c923c6c3650f191da63a9876701ad1d563aa87689fb30abc7ebc7d50f6721f43d94fd587420e8c28e4fd3893a134a7e8c2951083074c1ab833e8f1b0a2c17146618b720f0232fc8750f19032632f85870cc1031e063801701911f763ab87dc8f5f1d5c3d747458e8a21042bd4fcf844e222e44587ab90be1eaa3d2c8870f4921ee43e887a9f9b1f4c7e5c8870ef51e0e41e8782910b221c4424fc990ea21027e3c4110879) (ReplayFast.packedGroup 6 0x1d762268051016e42943f48849019a43bc05a8e56816f3c8c78e85c70b3e0f243f4884921e1013e0018051089a0f7487790a50fd61fb43f887590ebe203c3c8804f016e3d14779808b1cba1d7405d810b03351d7610a82211ec63bd47b0841d0cfa1212045c0790062022a05bc3dd0006013c85287e910921fb43af87eb1fe643bc028844d220206e406e8391016e1d7405d821504420a1488686651087167c2f6475da18a3bb4726813b006a3b1205bc3dd1c9e431405b80bb00f208541108e5f050a1a3473040dd9e6202d62cf90f0809f42943f488490fe21e443f6875f0fd643bc0b58051089a0e5c02d905d220e037488080b7017601e410a82211cbe39840dc868d10863b32001c3dd1e9a3c7c7a085c9009e06e42cf8f330722000c0668e5920ba42b4878875d1ddd000e1ee8f1f1e9a17247a081b91e660e442cf804f00063bbc86280b51cb242b4878875d909621244288ff30cbe1d740cd821504fe0a140ef82030cca3d3c20e861f208e1c4c01a8f53211a3b2a3aec2dd0dfe3d5205ac079110e00c420f87e10fca1d743ad80b5011a08540ef827ea18b051c0b3855b021a442a001cf411e3e013c0b58f4d00b641744348e590056000c862510d9e8e3d2477ac2030d1a0a02726ceed1dea411c1018417025103767f9804f02d6051c091812520e60374169819b01621d1c0168e57006a3932016c887005a3b22885c4f514ad3c8603c8f21110d442609d8ecea20f016c8568e5d00f202dc0a3812320e60374767802d0e9d4416297871ca207166c33c9086a203166c33c85eca1ff42b472350c5872a01e44438031218a1f8287ecff3109643c2862c75d001602dc06e90c4a1f70ffc7a050f98a5a10f2766cf371caa3b3479850f79e5a3c9c7668e52a1eb03e407648878062221a879c5a721a543c634085eca1df17242e88f4c9dcf3b9c77981b71dd143b614b80eca1d7017403850e9853603b2439c8731e6e3c6c0db8f24879700c42e38887211e0f2a766c031110e171c76650e780ba21ba727ce4f1de63bbc77685c7089a01440188ecd110d439640787e4a1c7113c2268f50a1c3131433050df80be404a86ec41301013f8e1bf8fe2a1b7107c8254567a096159c1e450c38d1217ea860c701098d42f606780cd1ca5000e2268f4d1cb23d0478f8079072a221c0b5804f0fc21f94005875b000542ee342866f1d2a21bc750487790ee3cca790cf21016d42a67a68f1f036e3ca280ec5c70791401e2ee83d89de3171c34283c920ae1222443c41f208d21f61bf82f690ef3ca40e08f4c90eb11342258ea090e721cc79681b51e4521ce0dc81c11e3121be11b885f8bbe06a2427cf290d0a3d32423c2d3024921162f283d8907b175c1ec41f78b6607da41dc5cb215120c6030901c905f0184803482b873a3bc2414c05900d91f7e33590c085fb0e5c17e46d78e161b5a0a4c1370291053e09b814e830305a40c043ad872a0eb23c6c3030f19053609b814c829704dc0a5419b82d6066a1e5c397079503863ef80e08f8b1f7c3e247858fbe1e123bcc7df0ef11dae3ef876a903320f441d47ff907a20623e8c83d0ffd1dde41e87768e9f1f443a7474b90621d2a3f7c8310fdd1ff642f87fc8feb217c3fa479790be1e5a3b3c85f0ecd1fce43987f28f6b21cc3da479590e61e522ffc87d0bfd1f2643e87c88e8721f43a147f990fa1fe23e5c8870f951ef644387bc901f21bc407475990ee1d62005c875001517fe42785fe8af7211c2bd4827908a15ea283c82f0a0d1f3641585068f97209c28347c99052141a194c7cd06511db63e583288e871f2419440e18eda0382005c74300151d2e3a5800a8e9f1d3c005458f8b1e18fa852c5d100ae11341e450778bba0f4a832c0512175417602d90ac85a30e7c168505982e241da820c17320b140d6386906481d70e8c075503380ae4172391c70b0e4540c62a890408e930e743a443d580d20f52812c39d204940861ce9034a007019c8184ff78bb240ca35ac70d0d6907760ba81dc835305cc0d441a782e6069a20ac3a10829064e0b88192832305c40c8418d82e206320c7c171031d06960b981a4877b0e741de43c3873a0f0a304c70f0c111c8638587208e3f1c2c38f471d8e161c721ecc39f07b10a860bb82a089570e8c255418b82e2062a392c70b0e490efe1ce83be87770e741dd43af80ce0eba7edc06b1fed3f461ce90209ebb14e47ed4f4b80a2015c7494ef188660efa74ec339066a0bda6efc0290b1606a20a1cf5d1e96050c6ef8ef100b6014474e90a500d93d766ef83f721853c863ae87e08427051c05d420d841a0cbc1094ef19bbe3c8402e8ef11eba050a778cddf1e42017477880551e963d762f283f720213c867788f5d1e413d7e02f806c9e57199c2f6482d8a0e0ca4795882c9ebb377c02981431eaf0fdc03a4f438bba404279ac05f20053b3684783c88763051c0b341439bbe43246ef81431de23cd43f38f431fa23b347a58f570dfe1c147af83b11eb93f466ef803902863bc4434c05b00d9050e79a8f4b10d2050a7adc37f1fa13cd67ab814303723cd20a1cf571e96377c790805d02860f741f090bc9e5720f43e641439e42050c79541ab80ba05cc82c85df047608fc0d54f2b9bbe3b3401c87e380ba01b20a1cf211eae3d2c2e381430fc61fbc418884d1e423d5c86d85ed02e6)) (q (ReplayFast.packedGroup 6 0x136c26b851c9cff08d484e4e63808a4382415c041105539862d88e57857a0642423c5a921b5182620886088d0f0a5417c456780ca406a109c5e5035102de0fa833e80e701d403980b71f2e10247e181b7108d01ce039885f1f7d01ce05b8f970d0e3eac109803d07fe01cc02e8f7f036e1c1c7e14213816e3e5c73f80d104263c5c7d98031083e01d405b8f9707ba0fdc2048fb71f86015434281b70ace395c7bf42139cfe1a1c7d580b71f2e016c3f38fb300ea0f741fb840508123edc7df8fc301a2107c44386850fca203c0db84851efe112c22682ed1f8a084c7614e5d8076063a72cc05d21551a1e05b8f970d0e06d47bf4687816e3e5c34381c11f85395e02e844b089a3f140278ec29c9f20543e64d8b8b760642343c0b71f2e362c34381bb1ed1393602e83ca9a430a541bf82f89a3b15f480849ff8afa063a452c3571fb91a1e01d805d0d0d21d62d8818e90b3113477847ed806e20a23afc03b00dd1a1e2ec85b10a1b424c0d481911eb6063a244c5bd032102e619a820e816f43242868f7f21ce3f1402e84891d861a1c7db805120ca11443f587ed1fe61d7c42c8e7f00f2217c7df80cd017208548178fc3110e02dc7d9485f880a01d242cc50d108f3dfc421c05d215920ee2de818e8d0f14347bf83f71e6919560ff818e8a1b43242448ec30a1a3b9403a83ff07ee10142048fb31f6e3efc7e18035214a1fac7f99047110e105c73f812903fe06cc7b4456d8076062a286c50d1f6e017c1fb90b48a1b00e43f18f7f00ea0ffc7d984091f8610147df84891d8601442e383dd089a0f243f58ff3110e39fc01c81b91f5606cc7b481ff057a062a244c05900da12247bf807500763da40d984091f85122602c82351a41111e02c83ca8883007c08043cb807601b2120c4410a1a111a109c2410bbe06b2027c24110bd00b61c082f88007000c02e802d009e3fe474d404f809e00b4001805d00ea0f740a1806d007a00dc74c8e4701a23a544378ea10426102474f42138b9619bc0d5c59f016a221a045c6c70b31013e0a18075000600b44238e9b01163a0c02a805d07ba10241ff8e9f1d32013c74b90d91d46133c1e590fe809f00b403a83ff1d32102474f81430006211c74d83dd009e21d487381c11d29022e01688471d36000c03a814300ba0f7420483ff1d3e3a6402788750bbe439c8498e9505da070474b404f80ba42b4723841f110e1f9440790bb090900b603a84090006017403a83dd0286013c22680510d0e4364856802d1ece39742e680cd07921fb43af82131de6133c523402d80060174856804f00a2050c226807507ba171c1e487e9109200b406690bd00da393401e866f1086395a016c143009e1134028807507ba171c1e487e910921fb442c875f0fd61d64343800300ba42b41e2821307fe393c045848921ee17b42e3805d215a11342b4856d0b3e195468e802d1e9204f40d5448980ea0f740a1804f089a01442e383c90fda203c00186870fd61d643af805d04260ffc04584890ab60f148568e4f21b20e448578167148e22940a384cf005a3c84731408b80ba42b4337883b10de39340458f4890771a144278e53208201e410a80b88d0f050c41d807507ba000c02e804f07fe27fc79680cf1e8a01442268687101642b472e4a1186f20e4a405c031083e159e242880d10163fcc3f485668d0f050c41d807507ba000c02e804f07fe27fc3438f2c93ff014422685c707921fa442489ff0d0a17b42cf81c11e6127fe85690f690ef0144832821f2161213e342866f1e5d20ee027805102861134001805d00ea0f7485783ff215a3b3441d80cd1c9a395c72e85c707921fa4424866f108520ee18683150626284451089ff071e0a5416340b7807a1f8a027c00300ba01d41ee814307ee013c41d859f10ee43648568f551cb217144438ff3109602dc42785ec816f01744378e61016d21de03a83f7000601740a18ec51cc2439c43b4ec580ea0fdc41d804f00060f740a18877016f017443790ad1ea2396433780cd016d076e0ed85989cc33fe48714e5f909617b2109c2ed034a049410a82128cab087c32a44c5898a0f0a726c05d10de42b47304847800601747fc407d80fa077241dc3f708123d3205bc887083e02da05acfed0bd9000e03a8003016a3a4c74a8409036e3a7a05ac00300ea0f740a18847089a014405a8f1908120ffc7918f1d0b8e1a1405dc59f210e0f2205ac075081201d41ee8847028642943f887910fda1d7c2e88051089a000c05a80cf043602ec0cd883b02163b9a05ac00300ea0f744238143214a3cb43f488490ba20ffc05a8f26907720ec05d484780ea000c1fb8409215120ee0a3884703351d762ad8481209900b67f98051072e3b2472b80df00f200b43a340dd883a411a05bd0e50909013e1fb90fa800701d4204807507ba050c7ab80031d263a7c74d90ef07fe3d2c74c859f21fa221c723905d21e23a0c42487e903720bf474b86ff1d45000e7ab807507ba050c1ff8003072e113402880b702d643bc852804f0fd61fc40668ff30f2203747a28e5d20ba3bcc3ae8f61040604a420b813b1d9e00d406f904b0e8e169c0518f6503360b543828f368ebb10742d1904b006a442206ec44d00a202dc85287e910921fb442c90ef22021d740dc80dd072202d47a38203050e09fc332868d042a17b47a485691075) (ReplayFast.packedGroup 6 0xcbc16451cb817a00a28e4cbff021a2a528e3cb1b015a29b28e2c2990d691d363a68ec8a3870b241658043031d47064d589ad0b3146fe05080d8a37b0a5c01451bb8da61c228dcc35710823f7c14c8598a36f40c41b98feca36b14a443d8716a3671fe43b151b18a7605128d7c08302891f6e3aa87daa35b091c8cf824aa357104420981dc8b7f3f7c2df833e83b73f7c0ed833ea35302b48a045bf856a0acc14c85bf0b31469e130826b15c1469601f8874a3471d9c06c51a180c6204a8cfc063212546762fc86a4a3370a6419f51998156053a8c6c3572319465e8cb8b77015a29ea8cbc0ab015e2b028cacfcd071102de1ab82b3016d464e02083c2a32301740d2518f815a15440a7516d8a6645b28c6c20b23170acc19f518981fe05128c3c13b059d4616057846301b1460e0448fab88c63eaa8aec61522b9460604480d6a2ff15340a7517d86ba0274107517b8156042c0a451798fa60e228bbc381067d45d616582c901f6411a32ac03f0ca945ce0578226a2e304442a6814ca2df145c21e516d86ae03fc04e8144a2d7070c0bc82cd22d303bc09a45bf876a16fa8b3c59922c2067c17b46b98d721c6a8b2c10322c7138c09951618dd21bb42cc515f861645328aec08903e1456e18a9148a2b31f443d151578f4a1f4a016c2950059454e1ab9152a2ab118c8a8515384f206140e9820aa2a30224877514f8cae19642cc514d84e20e22872c53b21c93b9e1b98ee69d8711fc761480b87be202a8a3c5372299446e20390ea90b3033c42c41e18692078287bc6d5223542fe2dc91469e57170c795448586961212423c45f21ed052e2a6814a80c3018485f4139805e211a070c13901c13d061ad8f409cff018c73f4ec9806a3b227e2c34d1f890bf62d8819080ab015417e43258b6e0c9289dc2b9227513162dc84c49077011c41d4fcf86aa3f3a862c53d218921160358844a0b3011c82c514da24e16dc0c880fd81fa051288dc29501fe446a8a5c6e90dda442a8a4c34504d60e228a3c3bb21c714ec8715145852e01ea8a1c50f0289134e269814ca283053c77280d8a27f1534086814c8a0f103c29385069e831b4438f407b848e092c03d8f408977011425d8f54a27b18ec39144398ab6059a192c03f040e064a173c42f08721472172c2e7064a0b9289dc0e50d59131602284c49e57166c79551399b3e36840db8da8a26f367c0d78d9ca26b09741ba8226a2673fcc8954431886218f2555caab015628ba898c38712bd44be5d28733174d44b60319062a0bf007482f512b8b3e412a1f6c3ed08623f42893c03f224d44a60219122a18f011c891474d8e9a431a893c5b7040e063a5b9c4af16e5449601d91228b571a5c2d58640a247080482351218aa6053a109c06b042521661f18858a23f1c1439050c38b56174c86150538b5617ea78bc68f1e2d29e653c80af157d1d660de8142800f107c003448581ea414a003c3df00621214405880d000e1d64046426d8d8e1c82131c26d04c6275412c8a2884c7095413189e084db274c4f9826d13c944763398b64a2370c64165424d8086093288cc5d30cb521de03c80cb08a221da88bc60109b144560c18208a22716d41fc8431077d4446036840aa21f1c0439046cf8d9e1c825b4c22116d1443603c80cb0119215e42b901f2095052e086814a8daf14d41ad86d6a217188c3168598a2130d8429e90c51fea1b1c87951078f821f5a303c70f0c0e147287fc17502e6091287ec115023600a2126c2c5049943ee0ec824aa1ef148c7d550f38c5618842cc50f18ed620fa877c26901b543960a28e630481438e2dc8e63078207ce04c814483df07cc19181eea1c30f7c70650db8a6e1b3c86250538a521afc38b9053217543161b08720a177127425a4fc38a7a3f0a126c5bb032509261268335049142c6318843ca153194c1134fcf8a5e3fd27b3c6531f9e1cc20bfc17f1ecd427625380eca11f0d547fa508d80c60692826c7b50559411e2db818e8f5f089c3d78454a08b1f1c3cd81eca0831b441644fed9fda089a7dbc34905160c140bd82ab1f6e07ca7fcc5b703191efe3a187bf05bd3fb63c187ac9fd7065c11147ff85160c1c282c2af0f621ee43e387ff0a0a12d27e2c6150a561c5a7e1c3611fe93efe3ee88009f6f1ed43cf4f978f3a1ecc7cb41e1864e07841564fb3864a0aba7d5c40f08553e5e0f88327055d3dfe36887209ed3067483a4f678e96209a312c62f0c4a16627b2c1a1048d3d3e1af8f4e9ec70a541654f618a26110a20cc41909613d562da83c09ea7145c2214f518f821dfa7a7c52f1e693d362ef81a69e9708247a4c5b703213d1e0cb82e09e8b103c22a4f4381de0b327a0c06300513cd63198ff49e63402422a4f238bc20f4a790cfeb055d3c7e19a820a9e3b0a2c3e34f178ba617ea3d7c7af10112086410888c91071f444414ef58b760632779c4150a393bc6021818a9ddf16c40c64eed80d2404a773c0890156095c0a790451dcb1d9c3c04ecf8b623972416c49d10593b3607282a09d8711b423c8ec29d9701947a14ec9895e43ca721c5bd07f220aa027c063009d01ce0398e429d8b00fc0c74ec3a096423c81944db8b7a136a730c0431cc13a8e00681908d5b1ab41504ea180820ef274fc5bd008e0f0a74dc1dd067d3a6607182bd02013a0e02182c51b15136e02383c089af))) (q (q (ReplayFast.packedGroup 6 0xd5c1c951fd995e32c40e08cbea2870c340858dc4a01b36846c780cd1c0137de02e8df69bf30c347b54df786ae42bc856806d03060b1c370c339041107d60e281f50dc20e446fac3191b5b42348c88f4d16ae36b461446e183ea0c643704daf90a6186a370c1c503ea0e445ab8bdb032e0a147b286e10f0f1c1437f8df71bf21c4c3938df30d1a37d2162c36d24460b1444546e183ea0e4405b81c516ae2f6c0cb836d050a199412881df054601d42fc8e5b185202bc911888b1d523a4c162c7ad0dc21d543c340b786ae02dc0ff82bd228507d66d7817324960a540fa82f90bc606a400e82c4874b36746d181bf1b510b1614a8357248507d6925829523fa36bc03382f3205e06a491f858b02e60d5c38480c703ea038c1d2906124a907d61ab81ff03ea0b1480647758ece1dd292ac02901030cfc28d8080a3fb057c8fe52538bc6018c0d4524b9b5e42348c891fd04fa3d94929924b2489494e926830d1b45494602c806d001e03026d7d1fd04fa3d946d7829505ee0d5c8ff81850dda1ba439991c0a49f1d543d64dafa3fa3d946d7827d248b1ccc5c44dafa3fa09f47b28daf24990ade15b833e9b5f49148f44dab9b5e1c4c6d55245a3fa3d94922827d249b1ccc602524580ea4914912805b052e13bc0935245832e09f4922924b815e49263998c86a48b01d41868ef91d4e043c02c806d215e060c166870109de10147bc8c970d023dda8fed1fd02cd48961ab805b244a01b2445c6530a9e488c4458730a3fb07145ab895512b20d5c92291fd052a47fc923924905f2178c0d480631852198c6d6c653015e36b2924c295023249060899240a48f0d5c3f19225830648928fecb5717b63d348c8830d23fa384a922c1c5244325544ac835724420a5417b9243a3fe06148b0524186ae48fc8308029067e024428d8151010148fe1ab818301f60b1a910c1c516ae2f6c8f48e5b17b60c340cb91f31d4d47f63298c28a3d3065c1868de8874b025c1d2511580b6049a7b2c1c5187e0c747b244a1894201b27b2c1c5187e0d5c7b28ad7222a0a541bc839304a209dc13e8b8b193a0dcc2a99199209e19243c18195111a0bdc36d8730a22b3d9456b81c5187e0d5c603911507260dec5c5920f015609748a2c30d23d144567b28ad7180e0dbc0e28c3f04a209dc13e8b8b241e435e64e904f8156466432491fd0f013d960e2815f187d1dc626187709083067c123451f849609142ef805d2125128685691148853454c32b8659229e1c348dc43a586ae04ec04891bd058d07161c281c485672db40cb8bec838b40e439b89b5136207141388315209e26d44d890d702ce454c4da89b104f2074c1ab838319120acc104820b0106027404b860b18ee118c06d87630ff23eac214851f0a4e0e9464986d501fe131c16784a1229e4512159d15304f2074c0c182b310821c343878caf229e16647b2806ca1af454c13c81d31a7a488486b523b870621028a9c62f22a5413e18c8f5a8f53025c10441c58e6e2e2c1308357062a071414a83190f521dbc3c9904f032a059c91cc38105ea48060818132a09f0c6414a81c302f245a416347a986ae0c6414a818506ce26d44d88fcb23322b5c1c087a9032a480417b47a986ce1e941309238838b2e2c1308367062a483c603923b07120c8c19081c485c31e0405587ab0445071691e8793038607143b0866503be0a8c91c87a90f820b843708c890f0f1684057922f01a617b43c3904ea47b1e943de82250e4e0b8291dd20f17160d9c13087d30f4a48e69118c889e8f1e941b38f46a447194c91152378dde047417c523582160b8a8c4c537231148ce2a9904283a307443278224a46300340d2516b832e45aa917c0af245b119c06c5223815e08a27adc295030a3d6c3869222a457043c37182e4a453088c913c32705bd489601c82c6a2f72e2c56b917b180d038e14b80e3058d483e9078c069fdb19247f6461f94da4664570461d8c663d022b4c61f0ad21872911c2951eb60dfc3879166a4430ccc14c914f1f0e091c8d687270bc63e228f1d1e303d53d1e11487271e8d487e36890c4a43b020c04481450a7631da90dc635041948662368c88a42f11b48c780ad0ed1035e04480a101ad48563198fc2a4272df40cb8bf884230cd410852119f96463a8b9c6310e45455e597917322ae45228b9cb8b165e32240e59172a41f065c5c5520da35e036a8a2c33306724512905c4370d3d48260bb91bca40f040c17c4f618a123d82902c333058d46fe8df815ca407116c06c5201a2c247fe38781d7067d06161ab81850da60b228ccc55323311f6e3ed80d8a3fb1eac11451d3a3a62e228fcc09d23611da63b4878089ab47e41e3850309a947ee04191b0a3f3119c1e38452a3ef1a7c352863509253d1e3de87a5032e0c247a351f586e6053a8f9c0af185147c614b8840a39702fc8e548839106460a8f7c0890a76307a0f9c0fb03e547b65ab8bdb04fe47ae186819723d33aac8468f6aa3cf41740ae51e5830601b28f1c179058d45fe055837322fd3d1e7a38327044541ae835800d20d14786354874c81af118c06b51df86ae18bc0c28210a3bb019c0d4481d903a186a8edc0f701f600a28ecc5090289475e1d98240a0db0d6483651838a5618548c14507893a141a8eac1d32359474e0558ad4a3a30ce419781daa39f11b406c51cd8672) (ReplayFast.packedGroup 6 0x439615c815f005649846c750e3891a438a43fd1ab067d0fee1ac83fb0106462415c86b702be498443f81cb0112481c56b8ac9157214a429d814501de465c56090a90f4e1eb42618755217643942778acea40f0fec43f80890572072c930808301560d641ba9207052a0de48cc87810ece1eac1118227032a191417b86f52453480c34e5207815646643c0877f0ece1eac3e082270c8a44d487285f9091a1a7289ad1b517d9439690190e490ff498415c837507f600ac597802b06b2057c30f877f0f821e043d587670efa21ec0419189164214a453680ab0d6e21fc06c845b071a46d457c8295240e088c89a81950c8a0bdc37a869ca40f116c04181c906460cfc38b850f0a3610842218b14a36b042c0cb830d245121fe1c9837923d62be21fdc87f04a20ae40af802b06ea363c0e583fb232e2b048bdc0d3249e42a28a2c37507f62b5a170cad722f6483c1704d8f86ea29b405592650c3d21fe15c835902be0e4c19983790d6e00ac369926110fe451481f835900ea363c09d8099248d45160e591b520f62b5c603920f015645128dacbed157202ac8f5487f86ea29b41fdc0ab24ca466215cc6b706b2057c0158b8b15c229ec1a683fb0c1646d49318083011246245b68b7d0a7614a40a2838d0e2e03bc15c887910fe3f2c40a90bb1706245448986c922161bac2a98377246605349038b48a4c72e2c1fd860b00562b841a6835902be46d4128802b15c20d3435b86d516fa14a438b88810ece498a8daca7b0d6e0e4c1bc8b490daa48cc5be91b50ef90fee0158ae106b2057c9309267010602248c48b6d0a76051415c8b7d0a522b840448b6d01060d3453d86b716ee031c8cb83fb03d21c5c43c8fcb24430ddc8c743fb8a7605141268ce724420cfc8d58445088636741fd90e2a4cf057c53d837724c229ec5bb9197231e499677280d2a4c7465c0695261805647da92fc26104ae2c1a92ec19505ed496e6d191911d4d138637984e124b3155c0ae5257861a04b292acb570e6e2e2a854c375015e42a283dc34d1f8a41ec8ae524b8aae04740ae5247831e0b1a922c64b236d490e59792418e662cb27b9c1bf1ee548fe9228b8aa44b37a46eb81bf1be148861c68e94a3ef09741348ae0a3cb178c38451df8856473e28184b4a34312748c2c54d09a5450e138827518793bee77d8e02a19f0dbc8a0508d8342093a827c27104ba2d5a7c3c6331e3f3c7c1c94f658e160d5c7e1853d218a0b0415a90cf02893bee6ec81b31bcd3be61bd827707251ea61ab81830f513aa62c585910cb5222e1ab913d0e16222a749cda31b2203347074e859c2206cc6f4488b8a7a43147e18629040607dc15c81448cbb177c32e479981923e1a015d21f00551e1e00b81a4885318cc34f42c5832e413a0e2c25d04ea2e22015c02b038a0dec86a41f5836a37aa0e2c02b038a07d4162842905d636b2214c2c5038a07d401582130666059c923838102ae2f6c7a6830d1c26368c706845118510b160fa81c5005610a40b3838117b6055c77c825116ae3d941428197058a01d43c342c580560e040e28bdb032e19940ef82a30bf21e6461480af1d260b1475447c386021b8c087922b1df61f0c37c8777059e03bc0964799832e0c041ab8179057a070c8fc8799183e1d548c28c2888533be412881c503ea2d5c015836308520e040ab815317b6065c61480af11163a9c16c8e849df307140fa802b08520e040ab8bdb1bf32d5c12e819723e63a92214c16703eb00ac1c5802b06f210a40fa908d034a4644033837906fa37e45a48a95094302ac2504df99bf2465c2504df9a28629ea250c25d1b4110a621481f500560df41bc8363066637e45a48a9504ba02ac2a991990f021d9c91f8363066a0d5c8a080d30106083c8ef91890c6a0f0c5f6841f1bfa3ab402c84a09bf307d4015837d066646846fc8a7b061a042c77c92251bd1471625286e70d9247128d0c02b06fa065c53d918d861a3db608592331bef458c3bf44299eca00ac1bc837d249a07d4214903b248a065c055825d1d4910a6015837d018d07d61c6802b9bee0c6401581f502cd00ae6fb918d239e07140fa895512b200ac0e991a10bbe3db4214865aa34307d40e28bdb1bee46348e7802b03a6092c0319039235a46842ec81d3049612840a88dd5186e13bc8fb4dd58dc6043c6ea4df783ea059c0fa81c512aa25640158f5b03ea07148c691cf12aa256401581d317b6479421491ad049606842ec895512b2074c250830d23fa38446fd91f1037a37dc8e551e583ea40e28e7c1c503ea25644aa802b231a3fa42149038a31b07d401582792071407e05691ce9edb1c3c300918c9bef060c6ed4df587c238920fac31d03e912861ab84a08f170a5417a41f5805609dc921402b838a37dc015831d1be900ae015878b02cd00ae0e2878b16ae37dc0fa81df05460c645ed85a91c0e4794015478b863a37da2d4c25d032e381c02d80591dee0574752810f0aae02bc64041399f9648ca015c25d032e381c78c8075215a01b41ee8e65005600f47b685a903021e2c80f8139080a3dc2703c25d032e379a702ce070e2638126fbc1f5038a492c9108df724aa059c14a8b5704ba0654920806705f230a436d83751115490614a895512b206a42f1924105f149565ab825d211a47cc6d05221838a492c9104df984ba37e2925c1f52487)) (q (ReplayFast.packedGroup 6 0x3264081925882ff00ac59780a3014205640bf8883852e0cec0bb8417014e25f48e544e182a61aac8c088832252028c0b3829923da028c32c8297053205dc8a785f50312472c270418981f6062416651299106054c19c91810146091c21a91ac9107028c0a986ab05321b4c8d381530d6e028c19c86ab02ce4604015824b0e6e0a5c0bb8b0712b230a48e580a7183e220c7e244358bde47920a9d1810d560d640158435165e301c61f8365068a09ac1858d3d22920cfc3ea87d703921e74271912902a639a221ac6ab014610d48f191eb0b2a47b62c191a6a3d700ac3558167230210d41ac82cb23c6028c07b80fb059205c48e58659238616042fa84e189c246ea8f1c35905920b2c07d802b22ea21d434f44358d56028c36986c9086a469e8cd90fb229d466e39b8954886b1aac0b380a306b24604704802b086a43ee39b8958886b45dc36486d306b216642f7869f0d4a190c21b8435014e051407b91cb21f609240d08028a3031aac86a80a2a2ef05d40b98246a2d30d648c480ff1d8944b6125912d048d426606190fea12f0b1c7b3818e9f6316dc31f4fa18dc61cc27a3c2950da61b248b34e098e1e425a6fcc0ad08da1da41494dad8232044c0144cad83e6019c12246ab814619461a78ffc85270dbc8c742918e1a466a114c26904ea2cb20f9c24b048a177c84941d186b63dfa051d21f04520c64051417f8d5631da0bec35902f20af490e81ea82a745a490e40a78a760d640f940a3a2ee057c92a8375005608a47d883011f42072c0a989af136630fc9078c07068a0e243e987d90f4a3d1c91e8797044a074405380a305220a4c0e1865102fa05fa0a9d17702be054c2d4c73717b50b6e85790ad0289054e015917702be49547d0834d039609fc7d8835902a60b6c39b8dac85b7065c0af8e070b5242bc8568e65028a1cdc8f74153a2ee057c92a8375005608a413f8fb10602054c0ab8df91b5a42648c88389195a38246e187d305b61f1a6fcc02b04fe1cdc6fc517b8e6e2c1a8bbc229063a059a8b5c4a70a39134e24e810d09a5455e077812ea28b0e0491b497d9faa14ec4be50e58daa41b2762cf671d8a0b1a83dca7b24662d227b3c2c70b760b2a114d21f045240e48728f67005608a47d883750e6e45127b3d0e520f608a40158fb11f42072c1ba8359185202bc2a78f670db61c242fa91ed052a470a83dc22920f630fc872837500563ec48a2cc890ca60c548ab513586ea02bc329854f08c6103c3d7512986b2020c09d91e2a0f700ac1148fb121ca3e8435b81cb20f644a439b86d50d6e0d646188c1f0a5214ec0a280ef185242a43d387ad09861d5485d8c37245e13bc609512981061cdc0e591f322f630a2872cb8b04521cdc5ab4fed852a45da15cc2b923313ec68d3925f16ad3e865838e7d8e6e2cba3c9c1cb24891aae23191808453487c11443298112034a170c0ab065108a6114815f05c2187e81d8ad685c300ac1ac815f04520b82194cfed23310b8692191f705020e4c1b18379247e072c05582e123d6493215cc783065108a611482b902be187c3558a7b04ae072c1ba87929cef1914352479386b2057c53d802b22ea0a2414a8a95032e0c3491e876f0f2645aa355c35902be0ae4114861f24c204dc015917505120ccc14a86ab03960dd48cc82e10efa0d343a146ab96921aac0858881861a37da30fc2290572057c01591f70c3e29ec56b83751101399e2a78f6691030d640af8a7b039600ac440829505920b2c8e18043107604ec09f85b11b322ae41208445232e2b0422d840d0ca6153c3d74d998112185473e8e771b3206e43f18e66910329ec54a8197061a031c8cb925a8c3f187c055835902be0dd411481cb057200ac8fb91990efa1e043bf87670f561f04113864511020a5416491c30b6248a2440c79d0156072c09b835900560b841a6915d0e8644d414482c9059620ec09d92030481187e15c8229005647dc5c5855306b2057c015861f0d561df43c0877f0f3a1d9c2718881052a0b241658179107604ec6c78b6d0482116c8cb80d89b1f022430a81ee91032d240858879861a04ca355c3770aa648cc0a6913f1692040c5c182950dde0be230fc33306f20b2c5a480ef0216410c18683fb8efe138c096422980560ae4570835902be29b41b980ab0c3e1e043bf87ab0f8208a49308373236a2be414a837905920b2c8948392845300ac0af82b923ee00ac5708a6d06e6187c3bf87c10f021eac2a980ab06b2363c04191b522822be422d82950592470c41d85b104821a7458a86450842107c1148fa103723ec215cc3fb0c160ae40af90e504ae072c3558ad7069a220443c87a521522b02440c6b70e2e14a436a8ac88d570d640af86b705720fec30590e51102020c8c480890156072c12b83750b66451414a837923321e043bf87ab0ea2088c0ca82f70f161b6c35581030dde1bb4903853b0c46051482f9072a40f31a463785531fa5451605581cb04ae0dd48cc82e10efa1e041a6887b0f561c5c11185292425220605581cb04ae0dd48a2834d03e21e6c3d08fcb1102053c27c8716a1cb0ae41ac815f06ea0fec305802b0d6e2cbc53680ab0c3e154c3be87810efe21ec3d5875121ca020c8c48b210a521c5c19191f70446089c0ca8727240e065c57c5207852a0de417b878b0dde040c7e98b26a3570e9c2588503084d) (ReplayFast.packedGroup 6 0x19248cb80c701923aca170c26505c13e862a58fa091130a2c1818888a1f70d7c89e50d78afe198a84ed19b13611b3e18d83928a6b14d4367504d881e118c22a4f439f963d0a3b6d04d0ed936660158a871b322f3231bc5390c6d1c76376808a8c6f18dc366871c811714e439187210c4e18dc04542e186e60b827fec5d70b313f5e18883889f8b00340624f9997461cec5e64f8b8702492a7a8c37506e22d227a1c7d32291052e056814a9e070d948a447b9826a1dde3bb87b89dcb082c76ac03f05f93b161168e9c9d771e543b24e8d9daa42bc7094e51818e032464386531d75374624691d68f1b37443c64e458e260ab26fcc5d9233d374688383889b630dbc8b84d999bf22eea244c047091126b6088854d05c63d440a649ab84f63ff2444c3891fae0ab2441c7b50efd1f0e186831317290c261848b95061e2f6a184c30506122e8a3b5c011003201b237cc733179916fe5c58375038a2e2c90790d715ad16a6107820b09a700fc6c543db8a2610fa194c34503d900ae90f802a82ff04ec762417d802e003404f41798aa60ddc0a640fba0c607ca06bc3772241028e29984450a2e131a040c315061a2f6a015c0d7063205fc0408c3f06d6028c06b829502fa3da40bf8081187e0d640158b2f068a26d44d880fb04a20c541c487d709c648e41198179196242bc7b3417f82be05f60b3808115ae028c06b829500560d3c18b916919260a541bf8e090aa60ddc4da89b106fe0a547a391c3059216c48dd86db0dde134c64c413f8a220572040c17d027e035c8cd90fb06b2028c14a83191ed20dfc0158e091e8e470c0c482cb01ee04ec040417d82be04fe09f816682f30a541bf8e09033e08b41488598827f028c07d80d700560a541bf834f1c120c5c8b4827b207649040bc91752386062416482cb0b6220ec09f813b0e121bbc27b817d088a090428d8405067e08bc6d580ad249105f63998d9918e905e636486d3052a1ccc1bf89ad1356459a06bc17f02f203ec0b38251187e00ac5978345180e0c2c1b283890fae138c3ec87670fa622144da89b106b2028c1ed853b014e05f464486ab0652326487e80d68653153c08786e3025a1cc4077921d06510f6e0158b2f18ee0224877846319110ca606d844f01a505e60bf85a9005605fc07d917b02f246048cd873707b6028c0b3802b050e0e0c1ac8959183e029c194815110d21aac87e8c370dc616fc6098eed078e1bfc71745bf8bf2123437f8e39198e16fc722844f1b611aae0ec809321b90ca61ed8c1f014e028c0b3802b050e25641c183590652427408786f90d5608bc0ac88291106329c19f46ab8706057428a86aa8df301d437f8dd48d57043c2fc848d0b7e1aac6cd8dd1089e372a355c10f00da1f8c02f86f90d5516fe34682310cae19642df46f98d3a093c8928339000606cc3e146ab9e263c3c2268e8c87b702248c1846310021dac877417982fe16a4015817f22f6466c0b380a3061a05e40a880bf0e6e00ac194810f1b8a1aac053806c82f305fc1869181005645ec07d828702ce094405186f9020605e41ed478b810625f21edd18123360a1c0b38737183e029c4348da30f1636440668e0f0d26384c39384511c2a0f6c706478b814e25641c183590276024c84b90fd06720a6414b8c37024e1b8c0338e15049e196437941798112118c0bc90ee8df34604015917b23361cdc0158329021e371474380750d56029c246806d1e0a017c2268f028d57307c09480891ca105e63b187650f3a21ec2718d8f1f8a495c0bc86b71e8505fe0af817e875f1d9c877417f814603ec13d825102fe301c56b8c9d225232220bfc0a301f609ec9268251014609ec1a7873315aa321c1b7810b05261544056877f219e1aac27184630106495c08dcee518e903ee07d8319023505f61ac80a12396034c07b91ae823703ec180802b02362cbc603878b187e0d948a487d709c61f643b387d50f3a1f4c3de834502fe059c1808c89240200ac59783590602035c64c810f0dc6495c78082e301de1be4193828902fa0b3a06bc02b165e26d44d880a30706155c84e815d01ae31da08dc78b023616a2194c3291851046e07d878b02ce469c0a881030056028c8c0917b233605fc180873706e2153c08d8c370dc60ebc322873122c622221d7c24921720ebc7c58eb508a23e6208dc959069a0e0c08d81f30392076487e80a7183e460c8ac915ca34f00ac0bf91a7021e1b8c37f8f00a34f4604015917b23361cdc194c02b02fe028c1c18959186e155c0ae80a1213a307c8c191b3065142761c1855702ba02fc05e80a7110600a407b909ca3031cdc61451298aa202b423690cea1ff4724087810b159d3b9629d897d81de05123c5c31d01f51aae06984e19dca05220a9c4e30efd03ee051802b0d56054c27089b1136a059c4be80fa89c31cdc27040fb8f160a547b4837f06b20b2c07d80f7027602042c191c2810300a48e581d9010125f614a835906fe38247a3478b86fe05cc87f81510f151386355815309c2028c0b382951ed225544ac835906fe38247a382cb01f603dc8e5802903b225f27b4c1191ed125f61bf833f048a06740368cae89c300ac0bfc27104d22c1a0a9c1530d5640e20a9d1810d56028c015815305120ce42708b2f180e30fc1b2826b02ce0c2c64491490fa61f643de876702fe09140ca922b05be)))) (q (q (q (ReplayFast.packedGroup 6 0x3f0a64ec3071d0d1e361b2878c9923003c7e24c3d801e00340614ad5832200642c082a0935b417c01180c08f8705dc012801b02460bfa37cd02d05411ac6150833e8c7318e4366871e8c3f02b474b44798d620a82159c36f135908a62a780af23c5046e1ae91f881f700ac07d8bcd04ea046c7cc86f906a22f3c38590fb176611e40af8a870a7a43141148b3903a60dec13b833f245e1e643568b95012e0064074810b00da370a114c55306ee09d461e40fd8a6e0d7404b80fc81f7046c07d838504e20dac1a1873b20720d7c29a830f19220e243eb84e301ea04d207dc11b045203ec81c90fb183e11e486282b321f6307c1af85351862149c4aa89590626059c0e98fc30c16431429e835f21f6450c015861f0f32020c06d87630ff244823ccc1451d06082230fc1d30e160d7c1c1833f218a1b347e186290a7a09b42cc853521f6080c1008145227603940cf81010072187c38184950f2b37bc0a181b31c61187e24a8e0e85672d5c324828522860c4c3828798838b0dc47d040fb82360d44015879502be1b3c30f870b0a7a43140e281d306f60cfc89d86ad028a006407d41c5838a046c7e190c50a7a0d4489e870b0d9e00ac3e182b30e060e2c0e2815f02360d440158ad5028a07f4103833f0d5a00640d290ad1df52b5601587c301de2b545a4875514f52b560e28eb2856737ec03a91911ed60acc23c84051f05187e08d83510f2a1b3c0af87330c3e301c13a830524661d543c080ef01ea1d9c8fc8c9318ee14dc23c920c8f2b046c13b83510e6600ac3ca870b227a14f48628fc30a6a09b43668629040608041c8838d03ee05148d780e501de040489d8015001a00e48b0859906262b5261ec0ab22812b5670a8ddb0e4e3a3432e85d31d091e5608d827704a21ccc5c583750e66057c30f8553015648648a042ad86ea4662114cc3d055a08a238ed00920990ab6156811b06a2057c56a8535245e3244602830505c303d43aa42ad823609dc5c4815f0722474c1898e508453046c1a88c9d0452057c367903b249a0ddc18292330efe1f043aa91e501ea1b8c64884eb192d08a664e815f2076046c13b8b8906ea46643c0825123a61dfc3e087ab062646d4602831b1ca1046e015811b070a08a47cc40a39dea3fe483e90591de2028a114c11b06860dac1c282290e7640e4596817b061e0e243ea879d0f6643147e186b70c160ab4193832885133bd47fc871e823700ac08d8f990df22f3c1a9853d05122e543e1815f150e1d540778145010600ac5ca82291b310a26015835315e22f34493892b04521b3c0af8281150e0ddc2a9828901122ecc38e8103029a1e043b3901f17750a260158bcd242e2eea08dc2290056046c1448287160e40e40bd8361218a14d477a8c3101ea376476382c5a15e00e400c810085131ccc114802b06a60b141bd828905c22cbc57c87c30a6a2c8407a875502be29b23aac3710aa6042c2df42e186a600ac1a487550e1614f48628fc30d6e182c0bd87c305c2020c0a280ef22760ac419f87b703921e840f642e180561f0c0bd82e08eab0d241a987330056301c0bd87c305160b8490e80ef0556057c3d881390c3d0a2639982c506a608a40af828911fe23ec5978a6d0a6a0ddc2a98313164203d42df81030e3a2c5423c91c7228116fe1fd814c85130d4c18d815f0d9e1ccc162837b045200ac0bd85bf0e1614f48628fc30a6a1adc77a86cd0d8e182c3aa828905361e540418145020200e41898dda8f2b05ec1a481ef0f3e1ed418982ac8eab3f7c704833f0466459c74e9075003a009c37781228b7f05ec114802b0c3e0c4c170921d1de2376c857819d00b642dc775810d19310b8617081ef0f3e1e8c3ca8755038e1a0487742e18cee19f40e38ebb21dd0b161a9822900560a040af86cf1ea216fc8628fc30a6a1adc77a860b05c22b8457c82c514d90b861708f51069205ec68b9045039641ea08dc02b187a2cb40bd8349246a301414583050236327486286b7055a1ec47e59236823700ac91a8c05060a0a2c596834902f60d4c11492370efa1e743d98e451b1e0aac041811a9c8b0d243ce87b31c8a07ba91bc15f24662b5291acb2d02f60d4c1bc831b02be0e4c56a8281062648dc041808918ea14ec0a28ef11bb642bc0ce805b246948de91b9239a0fa062c01d8d90a46f376c72a80370fc6417491aceeb216e043464b4fb781ea3eda38ec35506361c74045819f05f548be1aa86cf86f21b3a914c3550a69484e1018144a40f0d0c157520380860822900c343068a2bc2790cf210e2d1b9e37386eb0c4947de07a82ae842f085c16f46af8bc21aba8f9c47301b547be07a90baa1af15f486b51ed8efe1f048f251eb83960d243a1517d8c6a45f28f2c28b060e48d28f1c65320991c5e1a58716a1131624844507b96922b845be907b069203d4183877d0f660aba220c00f08810b86193828b152a0b845a451d78956156428e51c9812e05128d9c77d0f021d0c3d5828924ba088a136c35f04d94266010801b213146be7ef835f1361469e1af833e8f1b0c0c3c6519b8b6e18f28cbc021003603028c0c01f00320312171c30705c53c761b68f1c8d671acc25382a0a2f70a7417b517185160ab2894c4a90d69419e1b88fa10dc6043c83351258e1a0a7c19f5121a2421cec6148fab183d44866438fab18e9441e8268c809d67) (ReplayFast.packedGroup 6 0x6dc03485ed0cee217c72bccc11f6232ba034c59f0b3601a232fc05f0fd2015432f85cd1cae015c0cd86e310ad395e6838cab168700ec202904890db010c72b4867a34620e2432c03b080a43aa430c405197d216e3298649189515de3938cc685fb0bf4203807485fb0bf437d8cc685fb16c4201885a80bf0f7486485770b620bf47e886fb198e017c326885b9e2e21563938cc28c9b32f41ef8cb480bf432402f8cb885fb15dc1ee851b0a1e0bf426d882b0c9a3ec443384448c9b15dc1ee90c90e0e215409d864d1fee32ac65781b5196121562bb83310e0e16c4380833b0596046c0c6482b8a36143c21f912708790bf6415857700860bf419d8e611d0641b2326c51b0a1e193441d843f0d2a1112415c5770a1e14644158489218120ae198833b0daa1c1c165464d867a146c198850f0c6a110c34d820e8aef15dc8648cbe8aef017c86485eb07ba15dc7e845eb99720f8465a457780be43241ee8cb907c232d441d848922da136a02fc3dd20f6017a25ec33d0662062c0c885b7041d0fb628d850f218e493c22143d18bfa199c30d40699ac63ec469f405f9ffa32fc2f5805f196a499c2ee8cc302e216f490c8cab07ba136c2568fd1082e1224151883b03be3ff465f83ed0aee15e40348cbd0cde12f466286c510ca214c30d83d080d30fb42bc805f196a05c42de921919560f7426d84ad09120a8c7fe8cbf00d2215442d81b90d8a32c415f8cc487db05c402f8cb50b7a486465592670bba330c28a839f0a1e1c3c28d86af198e3ff465f816b07ba136c25692670b82122415184bd198a1aa436288610e8a17f41e8ccc1036e431c6574069a4ce17746618fd1082e20ec0ef85bd1ffa32fc19e833107da20ac1078cc124da429a02fc39f0e1e0cf428d870d0a2a0cdc287833b02e20e5493c859f2226486435785990b821774436804b00d2019402f83d1194e0bfc1278ca31956331c66182dd044205ac5a38b430336193436e90ca90db49e40b8911324320f741f2907b195605ac386870f073e16642ee8cc30a2a143c28d86af198e32f42e0859f072a0f548098ca709920b7493581b919621c1466286a90dca21b438d85fd1f623302935ccab036e32ba889d27907ca0f7417a907b19790bd62dd85b70afa167c1ca833706760b4468e804b00d201ac02f8ca7195633046628ca30b92444c66185fd044249ec66386ff05ea49aa93dc16b0d520b742bd87918f22066a93ccffd197e0f7483d4ffd82e216c47fe51138e1e177488992778d26196a935c70d0bc249aa90cc70f0e1a0e7c90c46b990a21ae430b460d8c1a001438d523589b612fc91a4e9980863a62721c3e11d9110c6387870b0cca1a1433d8cbd08623302023c047067a0cc472151138e1e0cf419b85dd1d9609143314e439c86444c1075275a05a01827fec70f0e1a0e7c7fe5273807e07fc8344fb18d323ec25b2c64716c949c691a84daa4df10948254fb18e1e1c2c7d8526d8e1e1c2c332866719823ec61008fb0a4d71374379526989be3bb2933c70f0e1a05c41ce85bd0b31498e2e385c91a5d359e2cf859d1acd1d7e02e875ea4c300341de525f863a26aa92ed25d14c21854520525d8c261844521525b857a41f292bc6350d451e4e05987929eff0d6c2978f7ea4ab042c821830707f5134e15f84d2a49f07fc41d486783fe469242bc5d110cd1f7e212803110ae1f7a926c03921d53c960bd83131e49492e6f781b11c1d37963898de4a493492451a846f1481492623e8477188d28b623d848114593c7e1a88f1ea48f0cd41c9524586aa1c7a84ac5210a82425485d52438a620512920c35522e5175e2eb83d2a47f02cc922512980c640ba214c27d0851216602888588c730d7c31c50f786b243da14fc29f225101ee8bb807a9f2f0d247cb42cf86b2476c90482cea47b06f40d78f7ca46f0b2473182c685f30cac17c4ddf82e6377a0fac1f51c1548d625e82caa44b0da489f51f580ce41ca6cac0ab23e9032e80680cb019e365290ec0d11b190f6603483d8a43317942cc50af887642ba90bce0b07c23832701ce031bfa0f846ff5213803e004404f520d835e37ba8fcc17123f146264498253112903e6008829701f2425a87ac3592311128e25190f48d970a6436548a3914611bc4504fc5a3323f128fcc175041547b629185211835478e291852116d5474e2928521133d471e2db8642a37b148c2908a3a87773f441dd87490b720b322d6c5ad0b620b228dac5af078146be2928521186936466c88dfb01a2383a8ccd199036e07046f451999be206d4708519386b2482416582c902e2476a8c8c53b087943d614b90f49cbb16dc72e50359076131a365c6cb2069462e29285231485450e007800d018144f623b8c0aa24316d41dd50af8b6a464a83dc05f0ebd41d63bd814c85770aec8c5503b82a203b280fd01f2076376c0d99224a077407c0dc9224a03f378470881b124493f166f38e03037237ea75dc5250a462af2759cebb1d653e8623e8c489f330d647a8cfdf237a0cfa759ceb315b609a44f24ebb84e23aea79fc1971eed2d7623e847716b93b1e29285230a4231b275dc25b04ce274a759c25d04a6275274ecf3b0e4e3cfa743c2531d0d3a362d986409d0f072c1124e8590763fe483e82409ca30a2c8f54e4582f62e8a6ccc36f23d926b68cb89ad0b31345e1ae853d2426)) (q (ReplayFast.packedGroup 6 0x122c2d38d8119ee34cc2d1861704721f843f488570992198c2ed8d8700aa34443378705088e36142058713189119be19b833b05ee181465f45a78fde017c0d5448b846e177c33142fd8fde19940288031000e01a4415805f0b6e34140d58d4501a20bf467b804f1a650bf63f780691056017c287870b0a3206d465f8d5300ee21b42d38d85098e340c82584af0fca31b4407873509150146028844d019a202a046ccf719da06dc67440078fde01a4415805f0e1e1c2c0b88007011a199417e8d89224e16dc3218cdf083e19bc6c181ab8b8e06aa337c70d079217bc31243c98bf2259a17ec00719861fbc20e85a30c16023400380691056017c28d85150a1e146417e8d830d42111c8118b430fd63fcc30b865f19bd0bf6332805f0e1e1c340b885b118ae113417e408d800e01a43f7882b00be00d46c4841d0792360c0468d490cfe311c2048cc2811b16c401a8d89083a168c02f865519be00c430b87e50eb6330c2d8865519be146c28a850f0a323b3c0ef84472046033403c808c87931fbc0038069105600d46c4841d078a017c2f4867918c6311c226840b05fb111c67d400780d21fbc415844b10ba001c66a80351b0219bc631806910561fbc1e2885d0896001c02f8cd5006a36043378c4b0816107c66e865f1086213201ac70f0e16466a003c06910561fbc1e2885d0896017c387870d0a1e1c2c28c81710cca33c489385b70c8634140ef8007006a18944b489750816107c66881c119a621b403b84c705fa33842578982806b1fbc225912700d220ac682870f0e1616dc32181df000e017c2c58035083e33440e081b719a63284667886d00ee00ec2f182fd19c20644671804b8546478201ac7ef0896449c034882b1a0a1c3c38585b70c86077c003859f078a017c621840b006a412c7f9804a800f336c6a280d1000d00d668285b7224e00d40188ccb10c2334443681c119a5012e22585cb00be1fac1e4804b079533c6034882b0fde1a7442ec44b00be1c3c38681710b6233c42cc8975083a107c42e870f0e1618f44c78cdd0cea19546a34cf18b62112c02f870f0e1617642f7863d19aa213432a8cdd083e17cc621484d867a0cdc123884c99ab10743348c62909b34d46a38675043a2de23f7c0691056017c387870d0e1605c46af884d1ac216c43f78d630c7a1a246b2844b10ba16642ea87271ad121762fc89688fdf21346b080691abe1c3c3f786650cd244646b247ef80d2357c6838d650896341c6b285cb00be335442e87ef0792012c6784d07909a35842d8870d0e1e174c82f8cf1879632d266ac84d1ac216c40348d5f1056017c387870d02e2315c2108cd50caa34fc67885c10ba617646b28d2d0bfa426a678c70f0e1a16644b485f9131d315e6318c4312ea17c42cc4c538e6a2652426c0691abe20ac02f85c718a633c45a187ef109a315c69f8d052202358a682c70f0e1616dc100864298af017c0e086851a9a32d403b8d670bd9314e2238cb496870144226901c90c31c3c386870b02e2449c2db8cdb0b3217c431e46c18e1e1c3438581710b6216642ea85f10c7a01ca2d3c59f0b4e361232fc1ff0251185e018926e8ad3127472790ba85fb107420f8d05224e332a034c069080a1b04430859d0b8e197c17e805f23fa3ec466087130cee17b4425884910a23fcc43187e9196232d40dc8e43195632940218b430c2e15a42ba81df0d860a8c0c54b4380be105c2128ca103fe39fc0be8ca310de4194661406980ea159443086c10cbe01a417e8cb10b3a171c02f870b0372070403a91fd1956395c66387130cee316c62c85ed0d261cf44248cc3182e1fa4832827b24a6328a430c2fd10be32fa42ac55f10661bde40182288d8301a417e86c11b0a1bdc6c346c18cbe1b0432f806910aa1bdc6ac48558372215442f8caa90ab219437b8cc68d83355c0dc8cc510ca34da32fc0690dfe217c66345cd9ace171c84340698cbe215403486650b9a0bf41cb805f0e0a10144308cbf198a167c2f6884b10923fcc3f48e4300aa3294653886d1d3212b43604861880a32d232fc85500d219942e682fd00be1c1432f8d611ace17b442487e900aa342c5a18cb48cbf1c1433282fd10c22d0c32f84ad1d3233142578ca48cbf197c2cf82fd0cca21845a187050b9a0e5c02f86c110da331465280b51d911b0602f85b7198a18362cf86a90bda212c7f9886321a60eb4360860d1981197e17e86650cbe218636d83c500be1454385851909ca218468884cf0aca315439a8c5290c3017c2e6859f0bda21243f4805500ea329a42ac06910aa0bf443086930e4e360a430cd531a8a47f40da88651a65215662b806905fa167c33285cd00be341c0dc85ed10921fa402a886123fa1a4c42a4d078b3e19942e6805f0e4e17b46aa88490d261fa48fe805516863422430cb4310c1315e17e8d611a9a06e465a88651a5921864328d0680d30bf4034886100be1c2c62b87330e72159462c4c5780be1c2c62d87350aca315a341c7131b09197e5a18cbe80d31c9c2e6805f0e1e1c2c0348d650b3e197c6c491270b6e3ec431e8cdf1a92105c0188683016a412a32fc59f0b9a017c33b85ed10921fa402a8d131686330a05dccf91ac6014405d465d8e1e08dc32e40698b9a017c38780c90cb608542ef865f109201a4696859f0bda19dc3418d351f6234aa034c5cd00be) (ReplayFast.packedGroup 6 0x5ac6ae8d6f0b6e3ec46a082ef1ada32e401d81910546105c6b886710382353c03b82bd1ae6012c67f4417997239740ef912719ae00c41778d6d1f62350402f868b006a105c89587e50eb64434679804f07e706dc69742ef9f6216dc34a82ef19710f4688c8d7085df350402f833d066e00ec203911b1e2e34bc6b88247043a44720b5cffd02d6061e0348cbe82d705c40b592190b6e420c1f98cc082d7023c0348e56811f06dc655806987e641ea028c00702e220ac6b58ffd1aee01446bc85b71a0a4864031cd43036e34c2028c0511abe001c6b58ffd1aee167c02f80631aa201a46bd8f2b10963fcc30b8cd903fe07046a1406980c635440038d6b1ffa122c6bb4063800e35ac7fe8d7700c635f402881df1abe167c64f805f011e34c485c806b05a60bbc6bf86a90b8a05ac6bd886f1a8619ec2f6884910d61b942648069200d05ae2e286a90b3e0e542fe86671e56212c424872f0e5a21447f9871b10d60f4430c816d000a05bc372841b08461c5441690d2811f001c6b580631afa01446af808f030e3d7c65e408f9ffa35dc2e4816b0b3e0e541cf805f0e1e146c38685150a1e05c4357886d0b3235fc68085dd0d523b247e48d7a80c7001c6b58ffd1aee05c42dd921900c501460038d6b1056017c0288cd900aa35e404785cb1af9023e6af84250e26023a245c1c10372350c65e90e71a61023e3858c4900d30fdc65e40558e1e1c2c8e34051800e35ac7fe8d771abe017c893803f20fa35e40c782a30b7635f402882bd1a0219dc0254051800e35ac7fe8d771056122a025c59f1d921d347f985711cbd001e02f806910561fbc00380511aee171c2cf85a71afa012c6bc8055011e336401f907d031e122c15e8d011c861f847f987e9109612f46a1867b0bd912f62e3805f24e633d48328d7b1fca19942f6448b9aa2070465e865f1a85023e034882b0fde001c0288d770b4e35f402580551af2167c2e3805f0e1e185c7f9884b011e3bc415e8d51037207046988d431e56122c6bd408f8b3e185c7f9884b084a35f4287870b0a32340426384af162631b430885ec8097017c89385b71a0a350c0e081b7197a3544698803b21b221b425e8d7f0096340202ac1df0fde01a400380511aee167c02f8d7900aa35ec2fe8667011e3364212881d0c2d023e003806900a235dc01f81ff1a8606dc65e87e31a61015600380691af21fbc0288d770b3e171c02f808f19b207fc6a181c1036e19ec65e8d511a6243642ef8d7f2006343c2f6908500a9023e00380691af2077c3f780511aee167c02f8031084a185c3f2875b197a111c67a8079011d169e2cf805f0e1e16ec2d38d431a0a19546bc8cd9084a185c3f288530b96077c1e88d7b0916018e69881b900c5172e2dd818f007632f22d3c1c100c732f403b8d5080a31c04034800700be20ac2d88051017635ec6828d43224e336443b8cf50e1e1c2c31e870d02e2169c2ec80632126166400a81910632350c19883370b99169e00380691afa20ac2d88051017635ec6828d430c161fbc02f833d066e143c28c8d31048e08740da8d511cc2340426384af16c2244439386c080a316c400387ef00d2017c387833d0e1a0cdc287851902e235e40288d7b0b9617f42d385990baa17646bf8d310bb633648d281ff1a86091c10e81b5197a354422380771cc233d46be8d01098e11445b945db82d6168c1cb86170fc21fa43a286dd10ad169e00380691af201446bd85fd0fde168c2d8882b00be005443a81df0b4e195466c84250c2e25d43f286471b5d169e00380691af201446bd8d430cd6005443a833d0662083c19b85a70d4635441c9913080a3001c0348d790b62017c387833d0e1a0cc419b81710ba6166400a887500a21a446a1820f0b4e17366a88393070e17e44a245a7800e1fbc034850f0e16146473084d31a02131c6be84af0e26267a028c70f2231001e3f780691056017c387870d02e2001c02885b10ba6417c2cc801510ea02ec32d833d06621a4410785a7083a0f222d3d0ad198102ee387870b0d1218f2028c7ef00a2107420f80bb1b02449c66d40bb8b9a001c3f78051083e1c3c386870b101602ec89385b719a219bc66484d910b2113462940bb800e17343f78051083e202c2e3841d0b4e199402f884d089a02ea2e6c0070fde014420e841f0b4e1994034882b00be34146c08cdd0caa49cc2dd8cf90b9a2d0a2d3c069105600d46c08cdd0bb63f9432a4051800e1fbc034882b078a017c3858051006a169c6c0865d05fa3514027867f1a6631e462381b50816354c03b86828cbb00d46c0865d0472032232ec65d1a66168c02f8cf71fca429432a87eb19b63fcc30b45a780a201a441583c500be1a04623840b007620a4034805110561a04003885d1fca318c32a844d0b4e332242ec051000e176e40582fd8e1e0cf419b865b0192177c1224051800e1fbc034882b00be199402882fd224e341466d85db10163322426c5c700be33e40468ced0bbe07046518cef21b2400c67e8ce522060152405c04f1016111c655480b836e111c657466f99a206dc66742fd80a219943f780691056017c35382fd0bb619bc9398447194119be664865f1945176e2cf85c7210e2d0a17ec70b1b02336c01f81ff0caa41a42dd8cf71b0a11343898c6480a3199400387ef00d220ac1e2805f0e1e1c2c02882fd0d4e))) (q (q (ReplayFast.packedGroup 6 0xe7c1ce83a30a6e13cc27584c712da268c380816b1c4d106e00a80232482485404f4417933603d402f440786c205121fcc31714210fce29c81d0874b02ac1d243f18e1614f47ea43ed84ba24721e8c5f90d4d0f2645d846b13290eb607d88ae85fb1d9c06a42f58a76027422242ef87420e7485842eba48e082215ec2771fdd088639b8972843b239c055891883ff07fc4bf8615120107fe307861111f107d639a8964830f0dec82a416f8e721cf44af416d8216043c46d416b878e262a06ec5910b16160c2ca80bb23821ccc4da40bb8e721cd44dc40b78a721c8205ac99f074e2602046c01d002a01ba03bc16d02de1d0a034c2791149018e1a7925e80bf22bc015892a80b707d46fe4055910e0f9405a405185d64002025c57d0b0e1902023d0af098a051201ac1bd000e06fc7c140079f5206ec7c64005800a1224198833b006a001c1fc9234800f012c00380471aed012e01a800509120cc419d83fd212249c2023c0070096011c6be404b800e00148408cbc808f17a401a8005091216f4198833b0d6e0b2c25f8e9f20a20fb48fe4035800e001424482bf008e35f401a92670096178c6bf859d0d521c3c1ce870d0b7a13646bd85c10546017c33685ed1096218c36284ad20a232f2023c0050e1e0e7438685bd0096136493385e310ca014201ac00524ce012c2ec8007107600d40238d768097001c002883b006a011c02587071aed012e0038005107600d40238062806b00142448337016e20ea003c005000e0ffc03a4007800a012c00385bd02e2330465c90c71ffa00d2025c007000a012c8638cc080971c3c002839d0e1a16f402584d900aa499a025c00524ce16f40258caf086219d465f85d31985012e002926700be49ac19e8337195e32ac65f85d3048e330c225821d16be17c45bc4035995e32fc90c8076800f012c01a8007197e32bc03b8007000a499c2de839d0e1e1c3426c80558bc601462bb8cc2800f001c305804b006a116c2238054800f001441d860b067a0cc4025820f006a116c28a8337000e1a840288447049601ac5bc8a4b04ba33b405591e7158501460348d71000a0ffc83d805a806b001402592670b82017c2f48ffd0ba6176401a8051080201d2035c44d089633ea028ccb9195e330c65585fd0896087484f903280970014244924f08b60fb487a8e9e806b19fc3348d450ba63522003c6790cd2360a002c04b08b620ac003805f0e1e1c340b880050b623ff46ae8cb900a200d46b7841d00d635c462b8447011d01ae387870d0ba616641e4897e806b001c7fe8d5d0b62012c22d882b00be1c3c3868171224e00d405d8cd71ae2107c1e485990baa1c9c6ba4051800e00147fe80511a82012c22d882b0cca19fc01a8d6e80a300140038ffd19723b3c0ef8d5d0b62012c22d882b00be1c3c0b88d050caa35bc66b85a3083a185c3f2885300a2199433483d080a31c3c38690a71ae2174c348897f0b3100160038005197235b401d806b19ae01b400380511ade0174931808c80d701ac06e408d8096001c6ae805f011903760038d6d1a8239341f9408f889e33ca02ac6a705f901460038d5d0b3e012c22d882b00be449c682803500aa335c6a0866503be00c420f88870fca3fcc3ad884b221a33cc1f9804f1ae2170c2f640058096116c4158171000a01440348cc10b6e341490c926a80ef06dc655406b8096116c415865e80a300141cf804b08b620ac387833d0e1a0cdc0b88d811ac2449c2db8d0519b648642cc8d45083e34cc2ee80d11b06091c10e89e8800b01a4028839f0096017c387870d02e232fc6618cb50b3619e42ee8395083a16642dd8cc500ee32840479101109621247f9886b01ba3b241d68005194a1ae42ba806b195606dc65781ff20fa0af40dc8cb080d7177485c806b05a63fec26484dd0dca331a047ccbf0b9217146558cc700d621bc40991fc80ef107433c859b110e1f947f98853109617b42b785c90c3632ac0f3806b10de32ba028c04b00be01a465f8cb50b8601446578077194202364438ff31096440203bc04b196a1074322845b1056017c19e83370caa49cc2be8ca3089e310c2778ffb00d632ac1278b6880a3012c0348cb5083a0e5465f85c30b3619a4322860b073e116c415805f067a0cdc385833b0a3209440b587df0d422dbc6508c7900a2091c01f91fd00ca3fc4409807b0e0a03b46638cc5057a183435f8bb480d300ec7af405184a2191419e83370496084c5b7821f0119012e0038051009601a40c38d6c80d316c47fe8cb9080e3c5c02d8d708097012c028822100d2330c03b8caf07e2023a110c00710be32e203bc70f0bba49da025c0510bd201dc110841723fa014402582ef0cce170c110804b0b36017c72f8cb50096166c02f8ff30c2e328417a8654882f08842e1804b0cce166c02f841710963fcc6578705196a331430b8ec9194232940ff925a882f012c2cd805f0bd90bbe1108007197108860038069080a016e01d864500be0cf428a83370ebe3d640388d2f19e6093c02d822116be279c0ae80ad14e901de028807700d20bbc65a43f18bca01ac1f8901085df014403b85c30096199c2cd805f0fbe0bbc65084d3198a02d402f8ec9194a21b417ac3f105e90bbe12885e923f905ae10a821d042632aa03bc0070096017c2cd8d5d0fbe335c0db8d2f108632e2025c00700be) (ReplayFast.packedGroup 6 0x37432f80dd003a00540ff821f00e238ca10fc5910b06087a228c1bb0285087e321841b0c8107fe06e816b0c1607fc34e85a7043d07fe305816b08a21a8c30581fe88a3182c22881ff83fe1c049224451802a160c0c78143003a009c011827b1bbe037403887072495087e47b89670c2625c206ec5910b06183432080351f860372047c03501b901ae385803500d6023c22880dc811f01ac047870b006a087c24680dc843f02341ce870b006a017c1cf85cb0791023e0478035003a008c287821f006a01ac287816b0b221c2c2c186430d3e114619883370d361c1c1c9421f84f60312047c70b006a03742c8870b0b06023c321806b043e00d40b585950d3d087e047806b000a00d42c5801d04f61a6c0d48493080a19e2047c39f00d6001401a858b003a00542288cf31a3e023c6b7850f091a087c13d869b035201c46b685db836632aa10fc39f000a347c679816b1ae20cf419b824b1a82079410f88f08a1f1c2c06e445188a2007400a806d19451146385803500be314c1d0839d0a1e023c222806b0e1600d406e816b08a2007424690ab1985023e1cf816b00d60cf419b870b0b22160c1ce863f0d2a1a64246824b011a172c4b488a1015e2432035c70b006a017c0b5839f00d635ec6b5808f19ea1144629408f803a008c30c406b803a008c2ed861902d601ac04745db8e1600d4629805e8bab0cf42ea40358ac600d20b1c3e31c2d00d62b2816b02c60074011856101863f5401a808f00d635ec2288cf4811f05ac1cf8d71011e35aa01ac39f004e00741ce88d509ea13b40468969024600d42ed464d8c9a32e2341c143241a38020b5c16b00be05940b5805f0a62009c00e80150d1e3f5434184f509da0584037812312a623340868ca68d071cdc341468f82d6158402f468382d6017c1f8816b00be13b427a8561135225cc0b5805f0a620e7c013801d002a0e747ea868302c223b4091806f021a176a341cea9073e007400a839d0d1e01bc2e543f18ac20fc233cc391203d19be0d781bd1be119b600282088c2f3dac0d98f8482d7185c0b5866d1d51027e01380150046027a336c027002a008c0fa809f86c214f490f809e8cd31cd445d4667923a26044828ee711d9185e39a815f1d52106c47688bb0cce185c00e80150046030c4ca806d015a369a333c61702d63aa4306865f914611dc23e89668c1b0e7c00e8015073a183232ed1952449186e73781b31cc918660af80c287f30d3c1fc46179d521a2c30b8fc303e9185e30b841b1d51185e39a858b0b223aa430b86630d2619141a986cf1356497c49f830112660a2c83384ef1351185e0b5855b09250fb639a83ed117505ae75485910b16160c1cf801d002a0e740b5868f091a1a2c34986630e6a3f0c0fa83c9117601c47018269120a0d440e9925f0322082a306c5f92221169e04685b087931cd44b9416b9d5205ac0fa83c90b22162c1d0839d05ea169c29d9191087e198c1a9839f003a0e7492f9127215a050c2d8840b124605ec47b43c99d52116c0b58735079107d639e81f48b8b16442c185c50c8117ae2a1855e83ff07fc4dc89050c2626022edc64d1a191756002820a8b9b1e443f845cb8bd632fa2e3c005067a0cc413b820a830f09dc0c345c58a7218fa0b6c16d1272043446345c3869e097a2ddd24908ea28b22d8c39d0b6238c41f08e188b630e7c1ce8fad1bea3ed22d3c3a1073a1a3c34491908b47211c2af87fd107100d60868986800f00d4003459d84d2097447845958806124a2bbc5250a4626022bac5430a8e23522b8c0f524a915be3bd855e85d714ec7ea42b58bf242b4205425f863a0e4a10ec41b043a008c2c890fb03ba0a0412f82b5245e15ba15ad0c506c21c2c15a82ea8adf0d8438580270b2a0a84175c38b067d097e00e8015218a43ec140806d0b1606a43808fc4843b106c7e190c50a7a0d842c8858b0b06007400a864102be15bc1758145040e1b3c0d6806d0e02007401180c122723bec10e889704be22d210ec27504391306902839285d7106c7e185910b0619042b790c506c204ec01384c10e0a405c175456f86c2009c00a8d17071a222c269441ba18a0d8429e841b028a009c00a84c10a1b487c08044dd8e0a43121d6c0050a1901fe3188fc280bf017c03f8361002a0a8c013853d075a45cc011809f9f8618cc04f814509a714d408044bd86be18cc38f44a186be3cd2177c367071105ae29c82ee80ff22bc03f895904e2017c18789b5068e05ac245c36b0712113e3eb84e302690fee912810d07f50bd61d0839d0c6a0bd2226c4450d3210fa223c7d5229110c60e580b3236d01fe2c1801500be0a8c03f88ff032622bc00e801500da05ec18982691bb6108e1c88dd880ff017c15183ad0b0600540c8807e883b042c64e407f84fa057c47088af06a605ac00e801500da0c4c20e8537084604ec10481d300fe128448a442581563682211c39d0746131c3828db2883b0a8c4da816b0b06009c00a859513361b6408086bf1b79105e319908e82d705ac29b841682d703bc1ce83a300be03d44cd84c7083a2564188816b073e007400a839d09e61c144b6806f242d10761ce805f01ea266c0b5839f004e00740af88e1083a13cc275896d1346048c0868dc907c2371a20ec0f51336007400a841c82d7017c07a899b002a00740b5841d89e601ba0b5c41701de)) (q (ReplayFast.packedGroup 6 0x42b405d8cae82d71c6c12f84d50e5e05ac37e816d0e1605c43a689b112621ce4393817b0e8a26da3a6c71b04be1354397816b0dfa05b42c9858d0b0a165c0b887350e661c9c49391c102f61d1669286891a4d1cbe38d83310725097e38d833104bd05b60b981711a9634a40d78d3882d705cc0b8816b1a8a34640d98d2a82d705cc0b8816d02d6348a038c013003601c2396c9030e6a23ea392c1b71bc11c6e1a98fde8e2b004c00d806c8dcf05d40bb8351067d1b961be83551fbd1b0639b86c08d731ae44b046dd82e605dc43e46c58fa63f2c8c789908d5f22c4055891685671b8c15944d582ca135233cc49123391356276816100de19e4357806f02c219e4012801b024605cc00986c5113a23244a8810d06ee05e43c0877f0f061d4c3e08751111a0b8c49a84d50db61f0c1bf806d232e242c0558d9a89ab23241bb89510a9a22742c6801b00421cc4399895b09aa030c4a58ffb015a3a242258e8a89ab1534248894b128202b426a42e38dc60b8a362c16100de1cdc33cc9310cf2258447488b7134a0d0c1b492251f961f4c8a646c18e7626da35cc73312b51abe39b892080df13d4009801b00de05cc0b890c50e0a1aa6380901e8d373d0c8c7469582ee05c4820891e8d1f1c2c1b08fde8cf324c418889608cd309a4138825d11ea23bc333c37b21310b8e14582e288c311847a2447b88fa11ec2328a4a81974034065921d1b4d197e240846b1639183e92e89d913c2183c4f1464d9b9636e40958e0e8747092c1d182448c87271c22f89c48c7f00ac5194625849645dc21445498a521f2222bc54908ce0f1c22b45c58b8a30142dc873d17b9172e23182fc8b8b172c5cb85c51efe30222e5c5b917ba058454b836914320d0c18885cb2299186629391aa8b8b16e439b8bdc8b7316e40b28c048b73057c54b854706a6286430c8bfb0a4216e47e588330b8a157a30cc7350a6a302230bc01f00320022306c5471b29172e3e9921117e917162358bf48b730ddc50c918f17e9081685d8205227d16c61d3842684db14f47e190c504da3a322d3d02d0d590b6608691a0840b20543bf41fb83f6081419f42d585b20b547ba42d79e020b5c77b459d81f622aa2ccc3e30906415c80e45958b0e0c6414a85890afa0e7a136c35f04da18e47fa862903c9164603290128b17090482c81428b070edc04c843e86770cec3858331000a0b1c36c45778a8e41d42af4575808242bc1e185b90e4900260049192859f002416745638012482229fc0091ea1143e0048f988a1b00248ed44d9801236b2260c0090dcd022e004808a888b00247a344298012472a20dc0092371076e00481da87e300248e843ed80123d6a03dc00900f50f26004914a8747002488b43a1801218921cfc00922cd0e76004914e85eb00248b042eb801243f2110c0092211087600490f283eb002488541ef801241820f3c00909b1079600485988053002401441e3869e13020d6c4bf214105be01e83bc816b001405a8d1919a207a46a3416d800a06f40db8d1482d706f40d78d3281bb2b744e980ad14c502ee0028ca903ca330205ac005017602d469240bb83ca078c66e40b583ce333204fc1af1955017e02f86530c8e2e1202fcb750c92320a02dc85b16ca2d7a02ac70b067d008e19c832f058d00760bd81ee802b004483f4009802a017c00481f500aa05ba00ac3f1003a005402d84f500de027c2b28022813f0024110894480b7158c2b08fd480ab0d848b9809e806b167c02a4023873e0e743264009806a017c02d80090176057c0b5801d0046030c216821c811f09d406c402786f2009a046c3172051016e00a858300b60c740c8801d00da162c004835104fa1b3c04781ad006a017c0b5808d0bf210a41f68efa811b007400a806d00b6002413e808f006a017c20d839f073a19a41e487071c06097439a891c80b7007400a806d001209f42c583510d9e023c0d6803500be0e741d182f5242a057c04685751f8a016c2fc865f0e02157c41b84e3016a14dc27584c702da455a05ac05f07921cd405a408f80120d44367816b0b160dec8ea408d801200d402f82f50aed01ae878855e804f0c5c3434009801214f420d850f06a602342c88583004e00547fa8641086e14340a240098a1e023422d806b006a017c1cf801d002a0e748e9808f001214ec175848d0cd214fc03783c90abe20e406e876707421a5434c82691c050e861d0839d088a020c8774009811e00d402f816b0b22160c321866902be16542fc854500121cd43334595811a00d4249455986ee44fa287c15f00d614dc7ea803509d6156215cc0ad056b09a48a0421f90e6087c0dd81bd035e3de210fc61703623dca0ffc13706ee0ae206ec735120902361ce80dd073e07fc10f8241011a007400a850f0d2e44420ffc08d03fe0e7c00e839d056907fe06e83a1073a464404685910b0607fc31f450f82d646720ffc39f003a0e7486290ad0e02102a046c08d03fe25c401a873900bd07fe06e808d006a017c0ff8539017507fe06e808d0a1e07fc2c8858307420e7421e863f06aa443a0ffc1ff0b61143e06e808d043e0074855421f87420e7421f85c5048107fe01a805f08ca11ec4c7408d83fe00d402f80dd24820e841ce835323220234334803500be11f42d886970e0e38044d5859c83ff00d402f80dd24820f2206ec03500be) (ReplayFast.packedGroup 6 0x16342c28597004a057c33389ac804b00940b88173226e004c01080b5030e057c1524025802605940128021002605d400d90ad03de02d41a8839306f20c340ff893c804b00840098715195e0e2c357401380aa06ec3cc80710fde015400d802509aa0c6449a80131192048408580c0802705cc009801b02ee01b444e86e52476027c3e140c182e6004c00d817100da37040d78dbe80e301541388737116d015601081730026006c0b886b90e0e044420e802102e605c410f80550bf201c40f7813105ba1bbc36e80c10d8904c618a830d126904462ce8301083a1e6426a8319022223644d28985126e25441a3855106de0e247e690428223167420e879909aa097c18c830101de044416a86bb068e0e243e987d71f96138c91288c5021e04c235dc3fb11d104464a588c9126a15441b781110b7d1ae60368efa8b3b163400d8ffb004205cc0b8821f0b3a1aec35c85f9062a25044a583c712a11b161528da08d7700840f7817302e2087c03885f90d711676010817302e23ca47b781b11f0110760b0879884bf1e6412f801b004a135420e831902c2048220ec4d502ee05c41ac82c684bf00840b9817104be1c5477d425f804205cc0b887070e021bec16682fb04be135449a893d0e7e24ea152c41d114e223c059889482eb00840ba8171216602d2037cde31c7606cc6f9405580aa01bc35c40558b2616342c285970e8a255439d91c08043008439b86ba80431c6c2ce827904f605cc009801b02e2008444e88f51296153c02a895502c2030c464806d015a0ddc6ce82b51b3e119c0d989410bf236a202ac71b0b3a09ec02a82a48d771c6c2ce827900aa09ec4b08903116e0dac15286bb11d20c5436291488b3b1fc42ce805502ca1ae238dc71b1016204c0b2859c90271c6c3f8c0550fe11c6e38d827d101701543f7c80b0fde22da405c799054a202c26a890b0b2616342c281730026006c2cb817102c201b44d688c90156367c6ce8197036224d418c8da29017164c2c6858502e6004c00d85970e6e1aec48d88e909aa26b4055806d062a367c6d18197063224f23ccc2a521391c6e2c9858d0b0a05cc2cb871b04fe0e441c6838f02be3f7c4d6841d19d21e640d88cee8fe31cd439c89b68e37015445b871b0fdf1cdc44e471b80aa22dc39a816511551aee0b089b08d2b0a2c3a14325880e1a5202ac06f06c20c94385805502ce0a141c18fde864b1c2c38d405586c205d40bb805506c21c2c7ef81670706485413f42a58e7a0a920f7c6bb1bf5022e1aa808a83531a9430086a681bf060c2b1404d82e200a40ec81ef13fe06a2005c0df009a002a15fc2bf064916f62de886c8fd709e47ee471f86c21c7a003c00702851e361a1878c888b0c64222433b8e1a0cea0fdc00503f5160e29d85828f270f946fa425984b21e4a3f2c3511df1185e0088616811b0de404647e1881249323efc3e316850cf619a833c8bab0cc42ea47c3800a32a23ccc00519cd1e460028d1a873f0dfc1cf478d86ca22223afc35d0f3105fe1ac817e888b0dfc222475b86861e323a6c34d22b91d061ba922287db0c641f6472f86ea399a15dc00505750fc61b791e4867b0cf41f846f5853a1ad2373c1d322f916e61af85b88d831c2c8d341bb8376004c00d806d0d7506ee0b98013003605c40da81bb00da375a35cc6c10d711aee0b981711bb606bc6f446af8dce02d234ac74100de22aa347c3030516481a2dcc63323f1107620e80af015a230220ec90f0156234a203c70b0d1e0d7c7ef868f06be01bc0b886f50d2a0e2c1c6837b06f23e1c35d80c101f604ec2038739004a006c09085b911c61abc20e892c8deb1a3c03792150e8a03ea060c01b0042055c06046af8d5e238a347c70b0dea1cbc34747458e7a1ce44ad468f8dea09fc03790d50d1d01561c680548e5f0d5438d472d8a8e3b9a38dc38d1fbd1bd6009801b00da02d4372817302e23bec6f38dd9036237ec38190c48dcb09c413488f48d7b12ac77946bb82ea05c41aa820901691a5638586e48cd337b40d98e268bd7458c41b457b8d7a1aec2bd440782ee05c41ab82c685bb05cc0bb86ef05ed0b5e2a3904285ab0da41b288c4854b1cd44b042278e4e089a0b6c46b0bd505ae29e8406816b05ac05a837b06fa19a48c4416b816a0df41bc816b065605dc0b8831d05920b1c152816d02e6097c37a821e854b006c7ff425f84be0a9416b8efc854b0b7416a8f6a84bf3e2416a8f0082db05ac05a837905460cac18e8695127a1cd40b2893a82d705ac0b641ff8e6a24ea0b6c0b506fa05b41bd88c1117a230c1bc88c502e605c4129819702f63c620b6c16d016a0dec0ff825f11dd07fe05a801b06fa0dec01080c1002607fc03682a502e605c412981971b423c64055817b11310a96009801b00da05cc703889283ff02d41bd801b00420df40608379002600940b888f3127a247c44d81cb04ae48a41a480ab03fe3a5408082a51d01097e1bc837b1212241c09b837d00360094090810b04be1df40bc425f86f20dec484830705160d241b187b30e8607841c58efc82db02d41bd837906fa0d8c05d816b120624c4474893d1236072c1a4813705161d0c3be82ad116d05ae39a84d5016a0dec1bc837d06c623ec46e893b1226249c145813723d61df491940bb8d6e431205ac25f0e361c2c26a872d0e36006c0b5860b016a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291a2a6ca570e72296425b8a5b242a277490f8a031f86188486286cd0e7a28949148a4f0a8a03d492a8a150636030477a84e9862605ec74e44d98a8a117c26ac40f098340c405986531e6112de39a8a56896336648214429802212aa178c2f101d303a421444ad82be272a214c067024d109e18e865087eb09f436743ef8dde009a1f3c5f70d4d0e6e232855e87331c242fa86f500490e5e28880ec872b0c441b4869a816b155c05a815c85bb0d841f390bf096e05aa0a7c0930132008205dc0bb0e6a02ec16e814f02be0e5c1ca922911ad0e561c28545072a0e6c29090c50d6e12c426188350abe12b423b863e872f0e649149241026e151439c899d243e0e5c07a892e87330e6409b85452452487c4bb892501ea0e5a1ccc1370a8a0e541cd83990a461f2c4088833218a157c35b8477096248a4454414f85ba02ec0af88eb06ee053a16ec0bb0b9a02ec39e82dc87cf01147318f550e3d0b7605d839507360e6416e89470a4643147e186b70c16436c4a784b1102e1ff42138477113d0b7605d807f0e7225720a7c3f5117102ee16e83e7134202ec1f388ad06260fba05dc3e70852237c0a789990a9a02ea0a7c3e70852237c1f388ad06ee13a44c4896b08ce053a05dc553026e0f9c1ca84c1136602ec40d8779026913061cd83990a52393c26a442987ce167426083e709b210a445683610a7a0f9c1ca8fc3218a03ec3198631098a447c47e897b011239ca214c3e70851136609d84c089ab0e541cd8529096513061f3839509d626640af895709b224a407a8737136614f41b0816b1f8642bc88f8ed2896f42bc38f44298e6e26ca08ac4a7022a03dc87643f5932611ac2d44397872a0e6c1cc852109810b7616e83f5072e10a439e84b70e6a258a25bd0db129d10a608684b6872f0fd416e8429072e12de0af88d724521cd4475439785ba0fd41cb839b0a8213443a888370cce1cf44a790db12c614942af846b129912b646888cb2482224424088e488530e5c1cd854109a220943c2817887eb0b741f3899907ce152c1fa84d511bd0fd61f390db09590b761f384b705ba237c1fa8429095b26cc1f3815f0e6e255a214c4ad0a1a0f9c1ca815f09b2255c456892906d60c4407a856b0faa130c05dc0bb085115ae1f3914921f623f2286c3610a7a15d40b58045098a0f0c2da871e87eb0f9c16e84ad09920fd428685270a5225ec4d983e7115a01fc07d450d87ce0e541cd850d102212cc2a6c0f50a990fd61f38395072e0fd21f7c02b12510b7625684c907ce0e541cb82dd07de0fd66ad84f707ee32ca1f7c4ad09920f9c27b82dd072e0fbc1ff8cb685bb14842a584ad099215e41ca839b0ae615ac1cb850d05ba204425984b101ea04ac39a87390d86218c42583f50d5e0f742f683ef07fe0ff471346af87ce13da1fac3e709ee15cc2b583dd0bda0e541cb83f51f361c1c7d743f587ee0fd470d46678e7a227a31fc15f1121173639e89628b3b057c4ab454d925213661f3802b11590b960cb82e4896f0f9c1cd8399026e16742a684b709b21d443e685210a4e255c4d9897b06a645cc07d88ac8a1b0e6c1cc854b0f950f9e0b283e709ea250c286889f08ce2532286c3e7129a0f9c28683e7113e0ddc0a742dd87360e5c16e45938d8e04421f3c3e70b2613b44bc859d02c223422c9c16109da173403f87370b25180e02086608b9b1cec45984f512de1734233898c8b9b22cc1b5898d029e17322dcc7491d42490a2d4c8eb029e264a2cac00d1a39053e056814e8b27269c2ce88ea8983393c25943e78982164c26087370b520f9c2ca873b0b7217360b088e48b733d3c0b088be8b5313d423985a887cf022413584f507ce16a60b088ce87cf0e541cb80db07ce1fcc3b244c18aa61cdc26084f10b3a13b44cb44c1826e0e6c1cc85270f962044276859d0982269a2cec54d096e40f49124597821e1d6a2cac16111d5164e0b088908b1b1f743ab8fb30711161614a914485bb0b7440f84d08a1b0584465414f872e0e642a8900b029d13662a6813707360e642a4881f096d135625b88250f0a1562260c395073602ec25844b787360e5c08684d0888b0c4c09a4431869e416a214c4b709f612e220ec41d015e02ac561441d96f202b453e44078276480c08043ed945609745ad43c982ea05720fcd0f501fe0d648b481f9058d0e86521845f14990e7e0158a5e873b04cc3ba80da864b074c196829b04161fac01f802085fb3e8463b42f583a609e42d442eb86da065c12e822285bb0e641cd87c885ab0bf43c042cf80ca20f2152c1cb04ae44d2136c2570396460c8ac874c84bf18fc5d4422186663f8210ec7390e66316202bc0570b9a40ca045c5b30c060092009c013011507fe009826c83eb004c2ca41ef80260b3a0f2c0130a1906ee00984d8835f004c2604177802611120bac013085105ce00983ec82e3004c1e4413180260e82090c013073d0446009839c8183004c17a40b580260baa04fc013044101c6009821c8053004c0fa402580260792010c0130051006e85187208027006c0098325004a004c20388b08037004c203889d0026101c3858021003605d43578379071642b40f7830d113501563298430804b1c5401080130b7202d4203817302e2227401283151df61c1c0f74025804202d444e82671125004e0098175003642b401080130b26) (ReplayFast.packedGroup 6 0x423c87d90c50c4e1f74080800f03ba0cfc35687f1850248ba02fc7cb018e078433384bd02ca1d7424a805f01923afa3eec01f01ca3a6a3b9c77308891f2e0af84bc8ebb1d743f88c968ed3044435144bd88521da403f84bc8f33138c22247439cf21c9c73d44bd8f3212f43b481e104e210a486d81611efe431435b8fc30c163d3c0f0836b0f961d0c3ee8311072a452462f8c7b0faa200604480f51f2d1f765d88bb901121b723a1c36b0e86200457747cb956e2afc5358a85158e022420784630622149c2158fbf22911e6621484bd0ed23d3c0f08c1d160a0224613816115461e6436e47699022078421484bd0ed21f743e58ad119063dfc87d8bc9072a2ca2408c73b0fbb1da425e842903c230e40b090fb15462c142a98377184e11b415c47698fba10a425e81e11022320c7bf8bc9068605845688369231e3f2c3e983110ed20e22408c73b0fb9202e7f1819f03b520067e58343062245e21afc35f0a691ff63b391508fbb078461c8c1d0f962a8c613871d815a154491086470e391f2e0b084bd8f9610a403f87fd186e1f2c21481e118de32040158bc7242a2c9c044826b06d60d0c86d8fc3191a182c2938fab10021f747eb42f586be18cc17a84bc8ffb1f2c214807f0f961cf460e81e1085214f42508b05011211dc86286b71f86182c2a290db243e2e84617852301ea157c41a87f90986477a3fdc5210a46319a3fbc09700411fce150921302d51fc62368c808fdf03d425a44d386c2487c26947cd862604ca3e5c7a9186e1cec64b47a98e7a1ce461c479984e209a458245e38bc61bca3c6cfe705411da6138827518711d9613a826916511d2e12e82751709163e2c0858e8d633f9c35847478afa064238dc7470e95199e38d8a788853078417584290cce05941388c3a8ccf078421487690f1a1d9461d879919360dac3338ad3190a463c7e587d30d72456c595479988521d9439d8c3a8f1b10a45c382eb03c2199c56980ab055a1e043b38c85245a13d462a4769885207843b28c3b04e210a40f08765187631cc3338ad306d232142a9846323511b7623180ad0db91d960b282ea8eb701d480f47438e8629aa3abc70d205510a639b8678817710a41e0400b8176002a2bdc0bb0af51d3e05d927a8e9b02ec3a7474b8176209a3a3c0bb0e951d1605d87468e87488458c473f859e1a921fac35107e91c7e6ca9043168d1c5e29486bf0e2d1896044809b8396095c0f84069870618d41ab81d304f2454c03482910baa026c08891f10c4919e617581650cf11c6e05580ad16e91b763b480d68cf3199c1758aa30d8619e436e8c2709ea07841bb80ad0d722c142a98c1108ce0ad236ec2eb0d8619e424786671546031c61384f50db91c5612b80548dcb18d404e8f608dbb2d540f080ab1822119c03a8da68cf31b0c0f0866715460bac60e86dd06ee154c2b28c27015a118c8c7877d0f021fe43a99183209a2c14322872704f219e435280750df638e236ecc1d03c2199c5518b55184e1b162a8846307e1068e2f881a30bcd1b0e3998c388ccf0584175c66719320bac39b8c368d7718d404e8dd08d7309e437346af853605d2333c7350ccd0a5e18982aa81ef09e40e9835d0706454c14887a90222092c31280f723e20a5c28c903a8c2f029c1ac829506323d8c7b4861703ca05d4355469b813a486a333c2eb0e7a30ea213c277084d192e235847718bd18fe1348f248bef0c3479f45cd8e722ca2175c15f05d516c613e85c285d70bac0b345a98e722b422a6c17b1bb10fc6055837304ba4502175c1e10a9a0bac07d835304fa16a45c186e718de09f456783770aa600ac5e387e506021b3c5ff90ff24660a2c3c0877f0ea61f041f882df0e4e06540c380a1220d16a613e802b178e2b3c1bb8353055a1dfc3e086cf17fe43fc183828b0b3b065c16f42eb8af215340f082eb0e6a2b4c13e86e718e6148c23b837706a61b3c601856b821615da175c54d0e6a2b4c0f08b87055a1dfc3e087810f560ddc13e83530d9e300c1868ad306a609f43678c03021607845c380ab032e489c175454d83c2153407d81e100562f1c59383530b3a09ec367812521fe15aa2cecb2703c22b3c5c1825700aa32022a6c54d0af31ce439a8c9a8a9b1534128827b0e6a2b4c5958b8700aa32122a6c3530a9a07822bac25d04d22b7a2a6c5450e6a2b4c59586cf18060494821810b0f021eac2a68b8700c62f2c2b5c17b04d23ba42b68dc28a9b02ac0e582ea896f1a647e144ad8d560082230c02723ea02321a2c13106490c0e29e8416842f1df43bf87430f82085a12ac55108c10786256854d14b607847a78a590e76059451241e18a9a296c25689dd096e28947bf8a030e7629641b58161218a3f0c86d809f00fe272c35b85b30c16188452785ef147a04dc12a89ef0cb215ac50a8303051607842ba8345081e291a2bac25102f61e321a2c527095a1a9433c845b0b6228c20f0c3450fee1fec40087c70f6a1f740f083888ad71cec52c86590bde12b4060819f0bce15ac2a68a5b095a3dfc501836b13ba0d14128830f0ae705ec1c487d50f6603d4158456b849219e42c8425584aa0154523454d8e6e289425bc1650959118632580b32062402423044ad94ae1cf451284ad096e296c52b873914b2027c2b589ef0cb215322b5ca570e72296425b8a5b0e7a28949208a3d09b2)) (q (ReplayFast.packedGroup 6 0x3dda165c7390e6a3252103c27703a60d447a582bc840716042c485fa83ef3e3c0908fb90ce23ef2090c66b0cf63eea02dc0ad16f5001e27780f70242016c29e90c51f8643ec90a83510ab612642dd87050e020e4c19a875f040e001a02dc4ef01ee048490f92291f86080c0b581fd071a43ec314870b218a48540fb80e50b66003c16282770a7a14342ad84990b761c0420a805b09ae1c7a090c4ef0241078e39a8b3c824303dc20e827d02be0d442ad812100c60c742d880c706660cd48be849300ea032c09d81e30596081c38086a6824313ac03a80f7083a09f41a882fd07260cd48be8ec70cce156c249836302be26ac06383f50cca048406583bd0276193434181030aee131217ec4eb01ee107413e807507ea057c1a8855b05fa074c373837b08f2124c33386591c0232f419f87050dfe1c1c3538e310c5e04c40db81bd053e37bc0a18ea310210bf607b827d05fa18d408d917d0d3621b40eb8e610afa1d9217ec0c700ea03dc13e855b0926199c09083bd05fa11ec7ed81a70bb21c7a392c73514fd131639a84c5159a2a2c54c83a7060e382a17ecec70ab61a0c23b873505f91a0e392856f0d051c9639a8ab08adf151c2b7860c8d071cd45b3466f9df619bc3928dd688f7048406586831daa3d24353441d81ee1f940af84ef084e156c24b847b109a1072428c1b51bdd1f9607b84ef0ab6125c23d88508f1b0d443f2418786f60d4421681870f1a3f9c7f28e0903cd21460af8351109a1b3c20e81d306f601d465e833f0f1a40b415085891fce46b23c6c37b03a607cc21680190f19107606480c700ea38046d3841d1c6919ce09d864c883b19cc20e484d84ee031c03a8da70e7210723f2c1d304ee1f94416c20910da1ace10785b7041116160ce811f216d11e61bd827703a60d44216912d105e40b423c840723b10fb628c86b3067d048604b9143019503de1af80f7242a069207bc35f242a20b439e8735185a11ac1af80f70ab6046c35c816701de2d6c2c283ed015e2f7c186812101b120b6275873d0e6a30d42908c2d08d620b207bc0f70871210e39a8c2281ef1cf41af8575108613ac07b8ec70e6a15146168c2310aa2d6a421c4eb0e7a15d4763882c907b1cd45d3482d8e7a1cd42a28c350ee62e9a3bcc81b0ef211121afc35f0e7a1ce4514435f86be43ec415c73d10550d7e39e882d06be20aa416c73d1056487c39e882c88a70f14229482d8e7247b43ae8c3318562e942a1877381ea1dcc2af482b8e6a1ce4620482797b22f541d38bd2903f142c8b7481d8e722aea229c543081e117c229481589b6083223dc46b08f6120462548138e72294a23ac739146911a623a846908be290223aca4b08ea28e22fbca3b148a27b4509845f0bed204615085892125161618c85848fef0d7419f91ff03a6198a3e5c5250a4229523bac6b9018d1d96331869e897710fc25d84428ebb1204235847718c51d2e6f781b91c610ade00282b680b7032402d8e348e3f38c43c98e188d531a6424c43c987060f22333c47d08d611dc621464b88fa44f223cc1d306ba101c7ee8209028a07ec28586270dde11e2313c4e509de420c7658fe88b9b12940124039807205aa2d9c101004202440b545ab83fa21c408044a5894a1ad2253c01f094e3bca2d4c0910fed169e0e98279041115d623584771831153629085231569131655e921515750ebe39a8aa8874b1cd439c8ad8857f1cd439c8a60849b1ce40d292151451069639e873514550196032802082431dd409a401b803610a409084bd0a7a105c1aa81e1049a15d2090c429003612f429e908f218a105c920816506aa07840d283a504f626ac09082bf025213141d74425a18a027c38186590d490e960d28429003612f429e908f082e49040b287cb03c20484835912702520e942628acf084a2e0a1d2d2410c420e442d584c5159e0e945c144c5a482192a0d2c429097a006c1d181a4875f00ac5e3854d164d0e8e29e8355049b447c4d541a58f9612f4214801b248214f420b8121242605f4091813b211e07848358129034a199c6d041a587221a643264121885212f400d8355024226ac29e911e824310a40b58121085212f400d90c50a7a105c1269229243e027c91782c50bde07f40d28efa83fb00640068100824310a438584bd06aa006c29e908f0c42105c1c687dd248216ac34c8391218a131431581650f9648a490f8101058a003c00a81dd067e44ec06082fb09ee084c205401b897a05940f0875d0035017e30680ab24c9006e21484bd0a7a423c86285b303c2048402f816b06aa1c2c1d787650e9607f43f2837b00360cfc7b283a30f9610a425e922f0b4d0ebe21484bd03c2059407d805f02d6020c9148545102220e43b380da8243078425e816501f61514214853d211e017c0b58203010648a409085cd10220ebc41c41218eba078202fc4bd00be0dec09d81650f9610a429e83552452487c86285a9058a048488f839282431b1c84785b306aa3a0c914837b0e160e4438f86270026048489d82330d5104860608121033e039417d801502011c7e2d9804b0116076c07291d68b5309dc0e9875e80bf03bc25e81650f9610a40f0805f06f203ec2a29229243e16a42408ad11792495460045a98a8a16a438f8fcb1066204640885210abd204639c8c8e80bf017c214853d097a0d543859229243e) (ReplayFast.packedGroup 6 0x2baa147c0b10c7614741aa8007044a1bbc18d922f05120a3c0af8a6715063f0c189817b0d1a3a72147c63b016248bc128822509de18f41478055147118f6333856e8c77089439a80b10c761cd41128007162e290c12b805518c918ee0af8abc8c730de40e5825706ea04dc15680ab0f0246cc3d5834904462edc2fbc195011917ce9148c6b0ae2487c5da446f826e2c4c5f48baf246617043be42258162057c1128007016211bc1ba85450e720b0c140922f2452487c2e2856b09af2b2c3b98a8888df001c39c8735057e2cc4396837d82be0e92112c4ef01620df40af8fc3013e43141a9853d2452011c03a855b092611bc00384d7039608942f786b70c1615142af8833106a20e47e587f909861d9c88f91510be6283491989c28be711bc2ad849300ea1c7c30c90830bed08962f7831b245e094434685f10d060654112446f88de117c23b8a2e844b0dd42a2855f0e3e20cc3d282250446194c55545f1a106137e26f90b689af15142f8855f0be620d441b87f90986138c26b84d581ea11121bec0b1000e057c39a85450ba2135427780c70e6a17442a2855b092601d42af8da710721ff41be44d5963e135453845ff80d647ca2f8c46f08ee275a28ec6d1238a3d0418e851d00e21a5c2f845f393b60fc453445f18dd61c222e8c4770741171e237845f18990b9618682e48b830dd472845758aea31922d1c54d24523aea2bad22918b914761aa86d11e8218742e1831d066645d226cca750c3229da25cc5f10d49129e53b92331689037606e80d714c50f3e1ae867a83470f3c0d1436380a60d8a234c45f0c75048633f812085871d7423442b785860ada218c7110cf1015e2e8805683f30ce40fc441586f210c2171c37105c50fb6415903885eb187417a43ab800e006a1d4c2770ca107d61bf81f486c7173c3a742e3821e0b8a0ffc09f03fd06ae1f181aa851f001c4ec40b18e7a02c2141c45f04dd02c605882018aea080207bc45f185502c639e80b101ee2d3c53982650a8e148c2758b530abe20d43fc84c3218a3f0c35b860b0c3213bc5a640b18e7a02c2082c5230a4231aa058c0f701620ebc082826e82131cd460b410589b2210a058c3630a8e02c427591ed0abe20cc7e59031183102c61b187390a7a0d848628fc303a214d435b860b09b2148c1b98547026e30ac4a48b9f184a027c90a80f50b822c042bb855f03960d240848105106620d441f87cf1f96130c14780d7097212d405882830a06193c2ff436381ee2a7429185450abe20d4261836309de2a6a1b1c4eb15420e9c90f8a8101ea431435b84b885070eac1d4871a83e303d41a487fe81ef1cf40f880f704df1cd461640f783e2210c07b81f1034a1cd45ad82a51615099639a8b5a84c71cd461a41f18a7a0d8407b81f115fe2d3c60c854506ea194c0e58a1f015e095c85487af218a14d40e887a709fa140c35b8c1b173a130c3f741f181ee14f438585570a46098c275809f243e3f0c86285870c161adc253826516a228845808b9f06c615140e58257069207c4411855e84cb148c2a1826513ca0fb42d142658a86148c29e870b0abe20cc41a88030ff2130c423808302d603bc080800f082a147424d84b50452288a131c0f70ab6032424a85c70506098c5ac89e50c8e09bc7c842638506194c7c8826504c5171e39c8c2a8b771ce45d245018a461d8c3b387f9107210ac280855e89af487c7e190c515d22bb430586b70c3111d639c8c2084df09945ac826f15b50996132825716110fb656d8089169d0d8e60c80891601080650f845f1441064e0f2816a807f064c021803e807300dc01c407b8e8a212a003c0f70402001c13b835106f60e4c0e9867a800f03dc03d83f5040201ec07b800700c60bd40af818789d60d8a03dc0f7040209dc1a886cf01ee080413b835106f60e4c0e9831d07da061c26b902d187a11d4103807b1fca3f9c30082a10d8218f226bc37b04ee155c37f84d6853b074c14e45b395aa07ca23ac37b04ee074c1a882bd0b8e1ac489643c39b163c7a1bec73513ea27440598a4c840313ac1e180f7040209f400385b10c3a0cd41be917d0e6a27d44e88a4309b229321e1c66b000e080407b830304fa0d4436783638a8a1cd44e88a0914aa15c450d420184021d9491480f68403001c3b290fb08d2156c24a8201042603dc31c86e706fa16ec72d8c9122520f0c277871f08e908362d981428403001c07b82010eca057c106403f807e05aa100c0f7000e156c1c8876521f6080424a846906c60f5c0d8420184023f0a2ddcf8b0f0e16ea106c6e70236027410643cd879a17cc3414765800e0afa3afd1bd2452462a373c6f10dce1ce452584d914811bc639c89ce8dcf1ce44f946838dd6179a33dc11b013a20b20d3c1a71e9a176434f4671876e102a335c15f01ed18ee2a18f448b6748f42d9462986ee15da30dc627217a033430d46279d2a3ac40d98ea48b673dc40d98f8c853b067414e833e868b067c2d9429d853a067c1a245fb89f2478c1f8854c8a131424845420d8c763d74741820c8b773e2c91880b48b671bc417d44d7905e189a262c46b08fa126639a8c4c80b702ac02d401f803e00448c080b4841f3b94107447b9c1e2144700421d8ab6087439a8c5a88f311ac240841d8e6a322a1b1d24b02850bf639a8c788363050c17e81bf03623df217ecfa90366))) (q (q (ReplayFast.packedGroup 6 0xd4c917831b06f21bb4346869909ee068c16d829b8816179417d82f70536048a163c03f0036151439a82b708ee171c4e88a09021a0ddc18985bf01ea13cc52a42b78e6a148c2af883310723f2c3b3855914e245440ff428386b61b447a08319052a45d2035c47700d5013690a804c849b1afc8f7409184f20242026c03f0506057c15b85450a461cd41638ba7049a11dc026855e858f1cd4291824d08ee157c419880305d209e416342e98e6a148c23b855f10661ef41718bdf10060244163cb5b045209ba048c38106ba074c048404d906e138c02681db17bd0ade39a8c3a8507485401f85450a46156c39a82eb056e0ebc0868377050615da15bc3f504fa148c15b8a9903fe11dc2af82c3906e138c0ed42b78a4604341bb85590aee1e0c22d84770b8e22342f885f91cee071215ac783111a071214ec10f021a26fa0fac36d03e9091e1ab81d30cda48ea122c34304ce05ec1948327055508960448fab173d060e58180891f563092048c0910eae18bc09881111081024613c81d307020d743f585d501220a7419f8245017e0c92026c38106320a540c2835723fe030434381130232040c814812f01de3d8c16386d50676060c0268fec83eb0c342ce41db821e21e20ecc0f52129062690f90db137a47bc4e4408d804e023400a806720e6425a0c3d229178502c63ab8110807f1cf4058803f030e11d442184eb218a487c385836105ea47b460d86b70d8e2e7457f834901ea06245ea8371060e0a3c1458a9d0a0a0e0c0e4863b067d06260c3803f0162210c23a921f173a027c32c84eb183647b42a2819f143e0f343258772822f1bbc1bf8359063207d414a91c5094e16147048025022e05dc7b3818900420b240ec82b6830f061c01f85450e6a1ce463c9229243e31ac0828bb505861dca0c3c353030e116c058827b007e26ac2128735074211ac632418782be1cd4058827b007e0d4c2e589ab09ba001c2a2806314862af458b8bf1176e0ddc14782b5015a15d2045c73d145100fe272803f0e7a0802025c7350ba100fe2ad8187044a13941f6870b000e155c0588383092a07c48628fc30a7a0d8436686d10d8e012c32081db067a00fc045860122d60a847c5811d0dde02fc14382db048e0ba4326813b0c3202243a1422589ae117c2728187016208942a2873d0706148c51084eb1446157c41988351006130c90f8fc3218a027c4fc860b0d6e1bac07a842b096a047424d845289af117c27284eb0a461cf490f84d688bf13942a285230abe0694003845f0a031cf439a8b0a89cb057c0c3445f8ffa20e2229c55702ba139405084528857148c3d987f90986117c04488470856140c5cf87ef1849117e5058a2308be27e226bc0071606140457342b984d200720c3c55b02ce061c29182b9074a48a490f86f108ee151439c84d6882b148c4dd84770ab90ae6058818700c60e8c0ff85450e6a2a2c23b85230ee613ac56641ff8e6a27420c3c55b030e059a0f8c73d0e722c220c3c18703fe0ae439c84770a8e148c0f8855e857302c415c835524521c2c0ff818708ee151c00385230dde0c6c9178ec504a2105414485a3011211dc2ad87390dba12540a1817b1779168e39c85a315e50ae60ff818708ee151c003900f057245442a387611f96410c234c7390b890ae6003900f011211dc29185cb04a217fc277821c83ff02c41d180b104f6172c1bd85c3030e1cd41bb846908ee151c0ff82b917ed11a639a8547000e2bd457d84b120861c9c3c08b1f0ea611a20ffd0430ffa1e02035c06b22a1061e2ad8167030e001c05882bf06aa1c2c1bd81ff1f86431490f804b0d9a1b1c0ed863b9d9a1fca0ffc0070bf602c415f83550e161bbc18d922f1d8a10547e18289009607fc30086198e7213a450345fb8e7227820c3c18701610e8639a83a0830f0e8c13d85cb06f6170c0c345f38e6a28222f8c7351435172e1a986ce88d302b423445a38ee62c8a2aeca6514d214062a287728973196425c445f860e117a002c005053913e639e8739154d0ebe39e83ae89b303bc7b144a78632348222fc28b069247da147c5470ae107c64198fcb2086171206ec8190f5902c60f880b101ba1cd439c854516e22dbc914851d16d6478c59b89e909de2d743b940dd83e202c414780dd2452148c39c854516fe001c4f98ae308ee157c04488351f86431490f87f90986182c35b8b3b085603d48e740dd851e13bc86286b71f86182c058815f03e2117c00385452452148c2ad855f106620d47e587f90986136491980dd094e18645a040dd8a3a3f0c315803f013e17bc914850d02be0c6c91786a900ea17c438f814301ba05ec59a445f88be11dc4f5446f8e6a1ce45c6428f83e202c4147815f0e490a3e39a81f1051e2d2c4fa800715ca0224919878116f602b42e5428f816207c41a9873513ea001c572808902be1b3c39282510dba2dea112c0891f86182c280915083e307c42ae80b1044a48a40af85fb0ebd08960f8855d09f202c40af85a307e2462a0f8c0b10e6a1ce411281f118f20a3c0af881c851f001c2a285f30fe22fba0f8c22506ea02c431d92290a3a0a3c237863d0396057c8628ab515062a4435b81f08c7b001c0af8a6688df001c1ba85450c7a072c237809f0c9e095c15680ab0ade1e043d5822320f2065432283cd0ccd193e4fe8571141d18f657b8b130ae2) (ReplayFast.packedGroup 6 0xe9415f8373227e02ac807821d0f02072c36d87ab0bee088a0e2c185014e14ec87b834f052a0c740bf909708c205c422180dd891a13da064c4ab005a076400380c701ba0dcc89f877f09c604342ad821b020a03240f184c9024a0e6c23b85f1015613dc2468e8b08d61cd40e2447786e644fc3bf87c1061a065c91540dd8192132408281e30736086c1f7873501b90b2e39a8a988193086c264812501910876086837305b2461416584fb09e611dc10e40c9874a0afc055810d044a032406386531d1d130681a82cc81bb2b1406e89d0830b0a5418e818506f20d3c08d91ff018211821cdc6d5063a0d3c87a80ff21ca0b341998299072619548d2857d0de61c220f1c27d0b620cd48be40078036130425581d909ca0764275803f2482001c0f187cb24821cd42a38a4d20623f2c41984ef073511962328a3683c700fc92084f90a4a14840f1814f164913e62a38d951f9620cc23b816d0e6a49042778c4c89cb001c27282bf201e1c5411244e587e600fa26ec609004913060ec802d0981135e35186a5098717bc01444c18e6a001c01f83f313a229c4562814f86ea194c0a740dd84ba037225ac73914dd128e0e582531fd5126e290856a88ef11f42b74475816602ac52643ef8a4a148456641e38a4a148463f400b80163bfa0ecc3ef03c607641f78475248211da0ecc475070a0fbc01681d9166d0fbe39a83ee8297128c0a543ef895600b425a84c104360fbc5c3810d0ab21dfc271810504360c741a780a710f22d2c14a83f522ae425a1f7c3ef06ee27d426184eb093615da1f7c10302160fbc5a544c388d62dea260c21b0e4912d610d846e895700b421c42658e7a0992251c77b02d9126e2928521170111de39c8b3a805b057c01684758e7a2ccc08283f304c9012e0258bb488bf43ec082442589021092229c739140d111e39a8bd0843f087c2b68fc486b74904082402d8e7a00b40af835a88571cd457a43e78e6a2efa1adc5bb020a01fc41e41db8ac6425a0e8c48d07cd07160ed8bf6829f095c0e58543015e11ac83c87af0f5a13f440c816c823320ac29c81d0805b057c01640dd88d602bc433816c805b0414016835b0a7245cc0e8402d8e7a04140d280dd085200b4137411382a2128a016c73506ea20ac32980af005a45b487b850117be072c12b842a805b11ac2a2853b06b246bc61a855f038a20cc41a8bdf110a200c26183190e62115c36d8c17005a17e408c8113088e053c4be40dd834a001c2758501235e072c12b826f215203740b64447838a42ec5ef86b706321c22216c51b10fd0e6e1cd8a3688571b8c39741d183a220aa0eac1d521b910962358bbc883b11ac5fb441981de046a10dc1d10a72041210cc07f0209085e09b810b042e052410d82190f7d0da61b4865c882b3fe4777869e879b050c7fc858a875f163c25543a182f629b219dca6d02f62a1a0e2c189104207120c4c54b03110ca61888fd901ed0c961b0828885fb153c26042f58bea044215ac2b51b610b8e2fa862f0d4d007600e830f0f3a111a124c24907a50b1e14582b2840f10b48968c3d040d09262c885dd2106092215bc34b0d2908060a981da8347043c0868a90820b068c02581050e7a11d2082c15f0402068c02582f50e724314914921f15761adc635810505c62ed2100c04b03461ce417e41a3856e08040d190db02be1cf48f641a3856e080429084fb009600fc2ad90db0ff614342a6810d06ee46143718be90e7a068c8f64201856e487c15b83610a7a1c8435b873d009600fc163801b21b6057c5ce8c1b01ea080484a42c7856e14f41b087210d6e1cf4025803f0ab60bd486d850d058e068c5ce8a9d18360b8e1bb8204858f0b1c5418ab5152247bc17187c510350b1e086855906ee0c945d782c717250c963bf87c10efa130c8f782e317d10bd601f801a856f1cd439e804b007e210c63982f502be018c18e8abd056e2dc4521810d06ee0fd487b8b1718da18e436d91a085eb057c0258bb7007e31cc55e810d0ab20bae3bf84e30f990a0e30e8282856f04342ac87350efe2dc45f887c10dc60b9207bc31106860e22025c73d007e012c15b82eb0a7a0d8486287a903a214d435b8739174a30cc07a80f721290bae025882b056f057c0ecc03f00960adc00d90c50d6e0d8429e85230e72076427c85590a6a0baa0ecc739007e0adc00d90c50d6e151429181d908ee48a44e781370ab21df42618a53093a10643e441d98e72431435b82e9243e48a40ec42eb83a21df46198ba5098647ba102c0f50409076654481d915950ba60868628858f1b8c8d042b7856e11dc15f42b7874a00fc2bc810d0a4618a2112c7390839060e14581f480d72f5c1e38bd2809b043c0868a8c80970134025815f0a8a060c90f806a8313043c3718fd2830700fc026804b02be1514291801b03123f0c86290db0c161adc15b82010abe060c41a89f90ff208920c1c6b70a46157c41a87f9098647bc0c18a22856f27545738b0308ee07620c4c04d0096057c2a2806b8a46140403581a48097013421c803f003615140c4921f00960ada0c4c2c70ab600fc914850d0346006c86286b70a8a148c0c484770c860ddc2ac877d0efe130c3e082e90dc60b8c16c8a0085d3284c8f789f68313431435b85230abe20cc41a88391f96130c3b385590312454420a41a3813e17bc7e1853d2452)) (q (ReplayFast.packedGroup 6 0x2ff208ac1e30f9a138c41b8541022a157c02d8485083a038c56240e98046010c03a84c9024a03a40ffc26303fe0a3c2f8405b8e6a31fa011c05b0ab604142798023034a11f402186b90a020a8c03a831304d205ec0b38155014637640a984c9078e376c0a18ddd0dfe0c7c34983d52106404c05f8fe280b7010c02d824d8d72041202dc05b02a713ac214414b84d205ec211405b808609ec0af83530d9e016c264812506f60e4c18084f300ea03a60f184c9049203a424c814b1b8614941348b1e829717ac12640e9822a149407483c717ce0b1c55840e99bfe372408780e8822b11ac2a0814b0abe0b0c165405b808609ec0af835303fe1b3c08685f10f9a054c16b40438086016c08a921504c9045602d845f00b60eac2a08043022a094c07f815508d604fa129c05b008604141d5811502361aec0778155004602bc329814f88ae1e64402405b8086016c10c826480b7010c02d82190a01016e10c81150086053c0aa4043820a490402182530522057c02d42918e6a2b9202dc04304a6490439282a306a614ec137811504d205ec189829105d6376c928873500b63a5a148c2690521010e1a982a304fa18d408d917d0d3617540218339066a0e4c730869f0e8e1fda129c15f05460d4c29d826f24820454129842905f21cd42a28a7107e211ac58f42f9822a095c0bd831305f20bae175842285f3376c175c4ef00e9094e15183530a7609bc92081150e6a0bac1298a7085d704542648257052305ec148842300ea49442468002852305ec1898ddb10be4944001426fa0fa3bc40a24253821a0bac8bf424d8a8211f42af4115820a01fc0d2815f04a607fc1268fcb10660dcc137811505220bbe277842885830c1c085813285231514086829101ea13cc1314291862616fa137c5450abe13f429282fd1499098e39a8a54822b1cd408a42538e6a27d2126c1ff0e6a035c23a89f4848b09e47f4422d86860c3c8a6422386860c3c177421b8e6a2e6416b8a8a84030d240bd8313056107be1a581ee83f31ce422341ef84a605ec0e5836d05160c1482287130ed9079619682f883c7043408782ca83b71cd454541d5831a435c20a41d18e7a20f20e2c36d0945068631681d0831f14a4126418586aa26aa0bfc1d91671025604a81d482fb0ce42d9413f8a421dca093c17b1789044e1a4817b02250466187824482270c148b8408d8e722a22004c5250a422c92003c009011a0a8c0038105075209dc0f1410982fa05aa004c009087103fe39e8262811b023400482a3000e156c031816681d3286c1348afa811b00242ad8167011a149410d80ff003600241d282bf02960892046c21b01fe006c18e8009074a1ce407485c521ee023464a86db06ee0b6207fc2a3000e00241d2811708d203a6085888105ad038e10082d6811b0a541a7808c81bb005484b40c99f8e196a034c36f093500a611a819d095900261518007001200a40348104805300241518007020a109c08c40238e7a0422004c10500121b5c36a82a3000e0e0c299802900c606940aa84eb08d643d407f90f7014e044c04180c904a2008c180839d0206057428884c70dfe1c1c1dc843b086603a2064c0090546001c01484eb09e6092487a808321ee1b5c2148063034a055423585010daa04fc03a830104d20e747008dff021e10dc1e38e0517cd00a60af8118801304141518007001202fc05e83830ab60324053815f03ca05d42b1815101da1464254850f045e0a4408c4009820a037412882a3000e0fcc1ac853b0446032400d854102be0a1c28081a502aa11ac00483010052020c0a280ef026a138c41b855f0e7a46ba014c54121de0e743b3810f1072157c292852117f9002635580a70192088c1ac838301c6002401485f50bde1a5c34881c505321372071c6ab014e0324111853b06b20e0c36986c9031e0444071815d0a261454093824f06720cf40bf85ef089a438c0d841558e7a09ba093c111070608b429f81a10309038e088860501c6049c033824f203e17bc19e40dd820a0a8c00383830b86156c1f9815506b2032405386ab105614040d2826903b607e40f780dd230e0a64148c0f909ed03761f983830b86069406e807500ba17e4246861b04190376064855b01ba032a0fcc18f0b6e074427b41db8a760d6436986c9058210b43818111241605120aac3f30546001c2ad8359019205541e484f682ab0e0c2e1882a81d31a743658110804714cc36a83830046057407f85110981008e36a8465070614cc1ac90f501fe07e41488155098e008c07485170d2610f209fd0f70a661b541c180ff014e07e40ed82cd195a20ec09f4465907612fc166413f827e131a089c11302e900a68e18029005b00b48dd442d8da61b2438181110d49107620e8a1a80130d643848009005a063c8e191cd0532044484686f2879303e481f86c9053245d21cdc50b1ea5088e14a838306b2185c0bbce0902ed087638082cc83c7074c1e741db86b202f405f81e503b5071619c832f005316b48e140238126029c13c912300521a3401140f9891a12e401481d10ed103a61c18359014e45a40fc80f902ea0f24074824e830b00a426e4023827605fc011908d0ac504562328a4c81930e0c08a80a702ea1aac05a402d8b0215f437940078956001c0ec802d01920fe4128834f0ab60a541bc821b020a13240c2842d038a) (ReplayFast.packedGroup 6 0x1d43b587ed20ba0b6c79e848d00ba1ab485b800283db057c251824704fa114c22b802b02fe0d240bd838f04a21134255824d096a1df43ce87b3057207b404183270a7605140778296896b115c256d221048912ae04486dd0489128e33280d489431ccc90f825289370c4c1a240c9a00a032224cc60f1f9e10b418786130879121e086810f152d120e24786a6811b022c04642e180aa098a0a9ce9707223a5209cc15f073a117c1a2813904a60c1c91482e1082904e60af839d08be0d1409c8415060e1c4414582b302a504e6183834b051603d435f82af02721ec2240c733087910c6183828b0d7e3c82158c17b1b7d053e83882b108c6086a00fc09d07ea00ac19d90fb06fa053c1f380f502361ae40b3801f08621de40c7401f87023e2c00f85aa829f0fd431a82651ba21ae411280af21f60df408d80ef0ca613ac015833b06be053c218447d851e0c1c10a44798b5e16d43534121824207dc33a86851f8111de19686e088031cdc21c43a19f9640c4175403d880200f41e04335866a07440b08a88800f001c1d0425f800e097a23ac0070b3111be00390fe8613001c1844081800e0202235c007209d11a6003920e88cb001c4d7445f800e285a22bc00713e1114e0038ae0889b001c53d4447800e2e2a21ec00714b910e60038c76886f001c5134433800e3182216c007147d10ae0038b48884f001c5ca4425800e2fb2211c00717c910760038bda8833001c6034415800e29421f9c00718d10fc60038ac887df001c5fc43e7800e30c21eac00716f90f260038c928773001c64c43ad800e2ab21d5c00715710ea60038a94874b001c543439f800e2a921cec00713990df60038c3e86cf001c60f435f800e304a1adc00715e10d5e0038bb2868b001c502433d800e2f0219dc00717450cd60038bcc863b001c5e7430f800e277a182c00715f10bf60038b2e85f3001c53642eb800e2c6a174c00716290b5e0038b0685ab001c59642cb800e2c82163c007090d0b0e0038482857f001c64442b1800e321a148c00718f90a3e0038bf284cb001c6144263800e2922129c00714bd09360038b6c848f001c5c44245800e2dda112c00716ad086e0038c748433001c5604215800e2eea103c00715ad07fe0038c5883f3001c62241f1800e28ca0f1c0071751076e0038b6283b3001c58641d1800e07442768bcc83a30ddc2a98bc9021a44fc3bf875103a22e9439b8bd106c214d45e1849d09a2001c5e684f517560f1c5de41d1800e05945e641c595521ccc55341b18d8630ea0d2c70d0e1e00920cec315061a282a05cc32b0171061e003873714bd05b60038e7c82ab001c7228b06827f001c19d4135800e4802097c007160e09a451341279c1e033c6d141158a7a03ee00380fa820b1ba437a40ffa30645646c7408d800e023207dc4a101f503a6135801c81c7001c1cf402b800e00aa036c00700d9037e1308367232a45fa06ac00701f627c2046c73b14b9022e00380fa80db05ec57c40698c92194c645405f8692189202dc00701f6289a025c1d306ae091c06f820880870e0c0dd819f1fc61abc17f402382f6376a002c245000a44b40ce819f001e169c35983ac800b09e40e9837f0eae09140cf80050262082a009c35d0b523f72004c1d304ee081a003c0090026001c415921f0e7a16ea003c2190026002400381d08027001c009802302be002404640138086117c39c804300be016c0118009030e012c009842506ee148403482e90aee171400d810306360d1202fc05b0012076430687810f5602ac0218023050248bc02f8af3038a2e5a02fc54709020fc202dc0090046114a021c023001207e2011c35b000e008c0af8042804700240828147004610ac1fa83ab043604343bf84e3083204ba011c1470046002402d81d904f6172c10d87810ece09a41f3846b015a036202dc547020a008c12b83530a760fc402d8429004613bc262405b821a18343bf84e300bd010e00481da804717cc004c0230012010c1af81f080871ce4021405786221632021c0430012008c41581050a7218dc0ef82a3050e06341b0911f0c7d010e01180090115008e00480570046041487d815f096a008c02b810521f6010c914805b0012151c32f813e80471ce402b815f0692431435b92290012008c565817b062603d401cc1350eee0ac2011c057218a1adc00480230636171416b88830225008e189817b00460a8c02b81df064a002431f8281042a00e2011c0572452008c07a90c50d6e080418987b880bf017c3c5812e80af00241be8009062604142a38057201e0eac08d809d021a03bc3c685bf06e611ba02bc009057e11e41a98009057e09a42a38057063611a486780ad0449015e1518009020a14ec0ef826f02f60c4c15f8ddb05b6016430f82248073376c01c8075081201b402e886910be0fdc1ee81b11e363bac799846b0216015a02dc0090e722c8a021c0090bf5008e4098009843200240aa8023001203fc0d2846b0a8604fa01fc0ad05aa0a4a004c04304f6008c1a9815f13561b3c0ff80e308520eac01f853b09de0a8c1a9826f02be01d402d85210a4a002409382690845016e2628545027e016c235816d107220dc3b384e3088a03bc0a2808301aa43bc0568a6881c7010c1268105008609ec0af83530d9e26ac18080e9004607fc81f860b022a148429283ef01c6)))) (q (q (q (ReplayFast.packedGroup 6 0x177c08e82fa83cf17bc04f41a983521a2438091048353431412c81a90d1a3f3c7a7827e83530a3436386cd0e0a3d3c7bf81a903ce087a146c68b1f850966366859282a73dfc1c2833521b6313c0a984ed097907de0fb8bd302ca108a0fbc1f702c2108a0fbc42304b22e447bf81f684b32a3c21184f109da2f840a98be283ef1cdc5f3412183ee0484340867d1f2908463328189811607c2059c0b304c504be06a825904c5045609f80ad01f708540bd82ea80fb01b4213405f834611340578218803b04b403e805f003a045421b921f218a485409a86b701f5045621b921504ce0c3a07dc43708be0d9490f90db068a04bc20a401d80be01f408a853d01f604b400e834f05ae107403f8fc321b60d9c30583e701123eda00ec12d031204b41b580f70faa0c4403f8fc3218a436c30586b7003a0c14212880107dd007686286b71f86182c86d836b01ee1f543d9868f01de03d40b582cb010600720c4c02b06b6109c1858f030fa61f64403876700fe436c1ab833d011247cc0c4825f09de12f208ac05f00fa0454084412f851604ba0f0c265015e0892097c0f506510426138812e80f70d8429a807f03fa042202fc07d00be04b420c837d040e094c071831d03c20ee4108838300f6028492c828d04f2074c656407b86fa094c03d828d80a60bf203dc25306fa01ec12bc0870871084615f837d04a6038c18e834308320c2c1b2844704c20e243e987a508d21d020f0c6e304e2165a03ec05f00fa057c103407d80be01f4015815f073901f6096830300be071c03e81df82be0ea20e3c15f05f101f602f819b025a04e4920809b00f9066e0af83a4813702240af83aa80fb017c0af8349060e04b409c924106aa1c2c7e190c50c1618840cd92130d5a071c226807d0396095c04d833f0f360e2c1c68d3b1e39071e7e1860b24820eac1a4828b06aa1c2c1bd833f03920dc40e3879b0f461f1c3e884ff1f5608620e3cfc30c160ae20cdd0c50d6e3f0c3058349060e0a2c0b580ef055e1edc3d082b880bf04b41d8819b0aa6490409b83a3038e017c821877d0606077c18784570b820d120efc3032482077c1ab82a506b5077e2a981df245215c41ea41df8aa6410c3bf87c10216060a02fc45f084a10ac21382ad0efa1e7490a8fc3060a182c02f41c78aa61b5c015841508be410c3bf8751031214740f041c38ff202242938fab0429068e05580ad0489066e8c68418825b022c05a4107821a043c54940e1852e068c5f540a986260e92052c4a5053e048a043c27101c21f643b3849901b101ee1c283ed00f618d4138802b063a0c4435c811b013a14ec22382bf01de088c3ec87d70ece138c91680d9025a07fc22d81031ba209047b090d103fa122406280858422057203dc6b9088e02bc15f4053857e03843ec876722aa10e405482bf08ce00ac18e817b04e20c441a180e10faa1f643eb879d0f661d9c3cb84e3038e070c03d80d303d6029419382ab01e6014a03dc02b063a05ec188827101c21f643cb81c3038e1f5c27187d50f661e742338085010e014e2e481ff02f60c441a1846509e60f2407a82ab025a0464146805300f64402070c2710056041c18e40a980560c741ca820702f6077c1388311070a43bc06c808300f2021c05080af01520f3407087970fb2041e1b580f681c3111c1c1853b063a071c0e185e90b920654070831f043e0a1c349848d049e1d6c197826e81c31194169808b1f16066c24684bd0f1e07fc2a58745078e0a340788107093e134407088248933118c15f42a5842a0a940bf4481816a1cec3998a2a86eb0dac1ba822488c30d748e443fb87f60d7a21ec46b086e096c22b443182da0b5a1fdc73703fd0e3e07a8430869f00ac19d42d59c7619f471842d187ee437a13bcddd037e389a108c32b0421058e13b871f0f26058a14bc1a302162ada140c73715b109de38f8e1b07be389a10dc2771842059410d4277850231c410d873704ee31e455d8f7f21b60cd40a98c6a850313b410d427782c2086a123c36522bd02d621e80b502c2273a05ac43d048e02d439b8a60816b0d8405a81e109da10f20e8c37f101502d60e88a29016a054c29a8a52848f059451440b5866a074405a8a2883a3059421e40b5887a1cdc7bf8a60812b0b4480883d3012a003405a4193a24220520bbc19302ee29ba0c9c2d503260594584419396520b540c98b2302a6091c0e84193a1b6064a123cf7f03271cdc598417782c20b520a6c55306ee37dc0a64153862203d41fd40dd86f20c6c1a7829508c2037434340d581aa09ec04580d50722054c0c9849b061a117c1bd834f052a05dc1644193848e0e440a98277061e064c1a2817b1e7209ec131843d0c8e3cec80282370ba6407c79b80750d0210140a14193a43e064a0f6c1ed0879091e13b830f04f610f430584990c22094c1aa872282a709ec045827702a63bd47fc827b087a49140f6c73304a5054e0a9802b0327094c13d848082a73f0c015827b087a054c39980e282a709dc823800d001e449c0c940d581aa054c22940d584fa03520a9c1df0502077c0f68391071a0e3c1288457005605fc0bd815f089a091c044824d0a7609bc12280c7015a0c4c0a94247848e1e6c7e5845702be12b4226424788ae00ac0bf834902f6077c30581eb03923f0c22383130c2a1e44126833f0a7609bc6ed8e550e26) (ReplayFast.packedGroup 6 0x1cec0968047030d009e03d8027094204b2013c06300f6009c071853d02be0e7418b8417030a0fe4187845704a20b82013c15f073a023400d837700f6018c18b837906b21bbc08b90f72052009c22b81950206047c0bc87810f561ccc09683f509de0c3c03a91dd205e084c0118e87086a1c9c7208e2f217e0f84711408d82be0e74264807b00c643dc20a837705b21b6c046812d07ea0372031c09f04a61cdc21b815f073a117c03d8733025a48cc3bf87c10f021eac085806308ae0dc40cb82e503ea1c9c19380b30455027e388801d011b128403dc07b086e061c03d8437008e023203dc13906a6027c03d86ce813f057c1ce8345082a03d404f812d01ae037c12880d50936098c818923f04aa1df41918327085a1ecc87d82af0d7e094a06fc5cb0271035e04f813906a60c3c367812d02be04bc1ce409f868a03d409c83f5008e0c3c129849b00730d3435f817b007101ee06a82510272057c1ce807b07ea0b84187408f80ea376a03dd22903d901c603a8dd880af031c6d1402380ae057c03d83530a7601c41d681f104be00ac04780750626027c0ed80df04fa0e440ec826f0045027e03d805700e207c403a808f0056097c1a9853b13561ae40ec826f0295023e0c4807182ca015e02b835f02c2027c00d805706be2a6c1bb80710db60b64074407180ae287460680d70f0622343be8a9b06ee0d7c04f801b026e153c03d811d0e620524265815300e2015c04f801b15362874606811d056a07dc1af810d015a01ec047848f1d16031c3ba84a70245023e02b8a9b143a303406b87810ece02b40478c1480e3015c04f801b15360ddc50e8c0d01ae153c08e87810ea602b41af817308aa13f40c18c150e66305c86290db00e21adc1028c0e8307015c1af8a1d013e49d46068a9b015a05cc00a807b091e41246d3417380ae2a6c1bb8a1d181a035c3c1888d0a9e0474398809f00360524265877d026e0d7c03d815388da112460a807f182e1524074414980ae027c00d8a9b143a303406b854f023a1dfc3a887810ea6043405684590a061342091c05717362bf474280750561047602b8a9b06be287404f801b021a3034056807b0c8e1c9c60a848f023a112c0918e910b223c42091ceed24ea3af208ecec124ea3c5206bc05724422a6a04fc05709da0d7a03dc0d7013e015c50e8c0d02c22a6c9108785013e015c0b08a9b026e30342a784ed00f603a62788c0e81af059404fc05706be035c0ed80d502be0eb41a9809f025a1b3c4d581f706023db206bc05706be057c1d6809f025a07e40f8825f015603a4128827d03b205ec0448349039607ac3cd8fcb01ad03a602b835f02be0eb41a980df83e202ac12f837300ae0d7c36781f7021605243bf87c10305027e108816500ae058454d8a1d18161c746064057813e1cdc02b80e91561015e06f84ed00ad046631a8482813f027c06f40e982c2037e1c283fb008e062204fc1610e76011c0a98aae80f7302c6088507181901c67bf8047066a1cec5cd40578e761cdc02b812d008e07fa02bc315070a0ddc25e913f00ae3f2c1a187370fa60da41168273008e28da02bc73700ae0ddc89f8fcb0fa61cdc39d807b175a01c40fb82b30642091a038c377227e3f2c3e9873722921cec03887810f5604340b990f716ce314413080ab01be4684191822680f7011c0a94071961e011c5884057946e3dfc4fd401787a616242c39013002e006435e404780ae1c443328047003a3dfc0b2831e80af1c443328047003a159402387110cca007427a8f4f1efe0474385805700fe0d8486283250e021a9413f807b227601c203dc27f064a0d84385816b24261ab4038c2330eb5015e3888665008e059400e4051861a2e3a023cfc30c6218cc08e862b0c4203040238283013e17bc028816b242601ec862816500ae13b43828565024601c2028c2831f8618cc3158621008e027c2f7807b02ca015c060811d00a213b42b2907300e31a9417d819f04fd014602384f105063f0c3158621013e1104319807b218a1b1c1b080570182047438580c300a2067c276822120e60742028c2831f8618cc3108047013e17bc03d84f1088214bc1b082db064a059438581dd1d6609fc0288efa80af0584023c05702be3f0c02b831b0c561884060922f0d2e1c2436380710e320a0c3198ff90d320e3491483550c620474023807b05b603a427781190bca058c0ec84e903c5046626f85e681d30a6c27b405782ce431435b90db1f8618cc141805703520c3c1a28415086e0dac1a482670ae5015e7e1863105060d84319807b0a7a0b6c86286b721b618ac31080c10c16070c02b80e906b60c443828e1481d33f0c31982830c1618c486d90c50d6e070c09a826b01d20d5c1f9836b023103a61b580e883870cec16b83e706ce02240e1879f0571070e07a87b50401015e3938fc30c660a0c09a8631218a1adc86d860b0e521cac02b826b01d20d5c1f9811981ee03d43ea879d0f660462074c26b011203a419e81c30faa06a41c44057826a0d6c17482cb01ea149c0f3801b23de206c138805683cf3e2c17580a10212118c207845500ae202208ec1e7023a3f0a0d4c31506260cea08ed0db0e2219940d4801d0c6618c4141828d023a143429e836100f6027c2ee82db08150476388866503520074346922f0c56188406084f70a7a0d8404f8167223e)) (q (ReplayFast.packedGroup 6 0xd74104405989ea015a01bc05709e600dc128845b1b22016402b4037806e015c27a809d021100de02b803700b313d4040403780ae01ac0688409006e035c73a8059079603a201bc409019e1fb401b8eb90fc606dc753406b80ae01ac1fe8e9f1c2206f46ed406b88b60944035809f21723f12035c25108b6364409380571bf213d421e810900f6059c1c181d31daa05047f4820b0d12053a02bc25100ea015c03580e3024e07ac0da8d911c1e3a8470581c3032a38442b38e0c836b09c403a806b01c6049c0da831f02c207ac1ac85b9040e386441781db1b8e2f540858a9c840f01d403580e3024e06d40b081eb104e081c4178dcb02162a7403181f0840f076c0ec8c1883d713c40dac1b5038301ec18f41b581c601ac02b811180ea383c0ed81d90865038e2b2849300d7015c03a825100d610f408481d302ce038c24b811080d7015c03a825100d606ac09181d30aca044208cc383195a0572025cd9100960c7a088c3cf023101ae03a8251091e049c0358ecb09da1cfa035c25100ea01ac759848f024e04440da8075024e16248cf82510e0e027c41d866e836b01d402b816109da049425e8271009a3712035c25100ae01d4247806b063e046604e8d9080d7094424792570232174c03a812705c609c403584ed097a01d4247812700ae20c40c2810f04ba2cfa0c2c7071b8901ae121818480af07ac1c3808100ea094427684bd040e123c093859100ae04640da830d1bf201ac6f6405780ea02040f58207091e049c0e0830104a23acc10b81110532158402b411189ae0bd40884057891e015c28b8411042217bc2fa86fb004b1ad401242118a36145c247814905ce120a02bc52d00ae084210bc7010d920442108c2cd059204ec19884ba840f048c04084ed097a0e1c03a8251040e09240ec81170aca38920f5c08109da12f40e0830109e20eec1c38075036a0c344138deb217201ac70b41c184e2014618980508223052435284790221049e0e0821104a2049c3538251019e38c406591270eb1049e1288211008e070406780cb0e0e1c040938e37070e07ac3898e33224e11420f5c30d17bd07061388da7042209440f58127038236a42fc81d904270c345eb41eb842209440f587070d4907ae138821104a2084c89c8da921723d340de809f047608fc0f58d9c8427011c6d385f90d121c0c0ec8dab1859084612881ab0246074c06f82110426052c27681248427048c0d5825103a6037c10884ed097a09c402640df84a20e0c06f815d0a3e1554108c07b0421052e0a58dca8423020418f8126840f09d4615420584ba09a422942019c46065471741ff9c4238b40ca8e36807700dc01d847680e301c461241f98e6e111a0d5c27104ea09a4584407180c63062018c0cb004d000e0b0807a800301c400084051bb1000603884f500e2000479483f71bb100060ff8f27028607e41e2809f0402000c00087ed1ca500060fc8f2d083e00c4027884f1e5e112c000403183f23cb401881ab03f23c64796859f1d86009a100c4ef00e107fe03883ff1bb107e61eb8dd8836300341e041838e662a620a6c315029904a60ec80b481ab06c439d8182815713c427a8f54813738c42108d9680ab0154044c165004d015e41d90f9224e1eea02ac165000f015406a808904fa09440af853b06a6015c0a280830136001c055817b01a60e843b0409b84fa01540af80890a760d4c1c882a304de09ec1898ddb24a204a202bc27d06a6015415180890a7609bc0af80d504f6026c1628056813713cc04d412980be3a5a04dc07504fa0d4c02a82a3011214ec137815f01aa09ec02bc3910626376c00380ab00ad015603d80d504fa09441ad819b00aa0852044c1f904fa09440af816501aa01ec04d813f015604a415687810ece0c4c069808906b504a60b2807b04fa057c04d813f04f607e41a980d5072207fc10080c70156392c0948da2840309f404482ea813709ec13e81f902be0d4c0b280d5072207fc175816501aa09f40af807b0722026c05581f904f60224100907d031615b48a18d8c840307e4044816501aa09f40af807b0722026c055827b0402031c7234201a0d604a46ce409b838e026c05492391caa04a46ed41ff80f602bc06386c5038e02a409f826d1d2e0a2410341f982be09f40b282e9075609440fc805502ca10ca0fcc16501a907de1d491e9089907d603a809e830b195c0c241f183e22a840fa8737159907d602381f115421cec56541f182ca0fc20f6c5dd07b107ae15d848883cf17f41b141e387ba17b2011c3e9004507761f5802283b711cc01141d988ce008a0e8c45d0045072e23f802283870f9401141a587c6008a0cfc3e1004506561ef802280030f8c00040b3852a02ca0c9cea10325062612d8222807b16bc01e418786da085a0bec33302f906160d2841a83071cdc64d417984ce096c2294173897a423c214416383a60d441bd833e82a71a8409080b4824f049c6fd414b819e366a0a4c09f1d961a9209cc737008e3192091c271024504be3938e34824709d412e8b5881bb0374011411f88e2008a08ece030045045e1e3802281d306f472a4001858611d440680012265038e013815f0d72042206fc383105e32b206ece0f21c2382a06bc0cf01a2392a059c319246d027e205816300450236045802680f700ac0134063874e008a013c027086e) (ReplayFast.packedGroup 6 0x1d401c800f1c1e0c7c046838102360274013853b02be01fc35c86350dca007c1ba90d10482034402287d903761d9c8df406b80060584013803902be3a14035828700fe02040a181d9010d02060af816102aa0dac0b080270006057c035828704fe03ec0ec815500fe01d401c800f0352034470787d9063e1d9c06c80a11f16006c08b80f31c4901ae00180391d0a0584013807502be003c700800103b203ea01cc15f02c2009c007806b00ea02040d480391bf60c7c1c0808f012200040aa800302c2057c013806b00ea003c040807f035200e46fd831f0702023c01d409190763bbc0c6818b0b2a0472047c0030d36046c73085bd10da04742be8094807305840af8027001e000c0358075010201fc0d4869300720dd413f811b01de023c22780d0811f089413286531c26007c18f403982c2057c001808100fe06a435c809106760df416b81550072023c1f340918006020435c816102be009c03f803a807303d401c408f81021a640b0815f000601ac03a81a90146023c6f187051bc902060b0849700d70584002808c807702f42184003800600ea029c5f9011900ee0b0808d02be058401d8367008e100201dc03b02c205e406d815f004e003c023805306fa099407f80910101014e0af873700d60afc02980af05fa024422340db808e009c0af8463010f021c132403786fa00dc1f3403b82c205e40af831f035200ec06b84ef0222009a01dc161004e05e40af831f0352006c06b803b030e10740f080db021e3adc0a88f048077199400e815f004e003c0c3803b04f203fa0c3c66502f71cdc00e417982c20232028c31500a103fe16b815504ca03fc1b34119823238ca0b6c17903aa00040b6873702f60c720bec7370839058e29690d0829f1a84090812c8253072c0ed821a80d338cc71b8e350e2601a2093c1291915046671481951c3904566dd81a51b6d044e7078e0b03863842084c707043903de39d828081e7420c79190771dda3f8a078c1c31c6d03a60e18e328137026c71d40e3860e0a2c0bd811303320aac2bd80f301e21d3206fcfa91f3a067c7d240bb8176181a06dc36708c6099206bc005092501ae12b837c809705ec0004005892201ec013804b00aa001422d866502be172c00e806b002601f604b8001022a04fc03e80d906de042c27040979ff23bd42b68e0480d7009c02f80c7080a3682009c15f00261a2c04b404b89221234002806b004e116c03d81a90096036c06b81d3242a059c1c18091063e0dac06887d90ece03646fd80a10a3d035e0238491091a001406b806a81b71244246800500d6012c13c84b701af009c0b680bd8e6e014a025c49100f612340d4800500d6012c25b8375010e034405e840081a303dc1c48347063902f601387d3100608a40fc404b892201ec2468027000a01ac22d804b0866085412281890fb21f5c3b384e322a2036c175808306ba13541488537028a03bc22240878e6e0afa025c48d0922009c03d800500d6116c043824d009602bc3ed4087892201ec246802703520014035845b080a011c1ba80bd014203643b387d9010e0d1c1c440bd804e3684057804703f101ae013845b06ce0994035808183c2089406c86f70ec101ae013807b04ca01ac0b38027010200ea035c4b704f201aa01dc383004e0cec1898d3d1bf602f41ae809103a6147c19f803b105102f619d82d70ada18fa040c31f0122011c035c2d702aa03fc1be404b86ae062412640098e1213cc36c4005800a09440048491004e172c08440058012012c248800507ea10f2002c25101220dfc1ae81d30009015e12e817e8027057c04040098026057c248807b0cca00740258027017a01ac10c8057048a0dec00480cf84d20baa05ec15f0922012c013825d04d210ac040830480d7004c035849100f6009c24683570cca00740af83a50aa2410c3be87f923060d6c3c08753009608a4040817e80d7004c0af84910cca0074388804b09de10a4183828b00f60acc013806b00b202061bd800880b309a40e34057851e085423e828b0696061a025c645091a1244013845b00b2012c02b806b84ba113202bc25d049a015c122404b80b2012c34586450922009c246825108b601ec2e5808104d201ac04bc2bd06a617540e9809702c6082c0c8817d0b021be2040c49100b2012c322868b04a2172c03d837b06a60e4c1808fc3074a0ea4145906705dd01ae175805705d1016e134835a80af103c02b405982be012e322848d0922009c22d804b06ce0994207800f073e015e2a780ad1e624882025c271004d004e2488013004d00de26a8771031d003e01b800f04e20584084809100b500de0b0846a8043045c0ec8e24801f003c2b28013838201ec01b843d0212074c007825102ce055c05f835d0042004404b80fd0026082420381fb0236204424a868b1fd10086084835d006e10f40b380bd017e055c0e982510042012c09d866d2031012e084835d087a074c0b3803702ae02fc05e8021224a20a40a8800f00ae046c24a86650806007439b841d09de466425e85e31ba900de21e810903a6003c128807b02ce0e0c08c835d03e6092c28a833f003200340be82a104161a2c7f3400f80b210f408481d3001e037c0b3400f80b2070400787ed006e20bc339400f80b20204084843d04a2003c41481c11b21003e0e98081001e003461e804b0796))) (q (q (ReplayFast.packedGroup 6 0x3abc00d842b048a003c0bf829303b21df481f887b0c1613cc38b83d480370234005802f000a0dcc2a98d950f021eac00d830505d6065c3a0401b811a002c00390790c8a467403a8da08027023400580070b950016002808d07ea002a002c01b09de006c04680050c6a182c005815f000e01d400984eb032600a40178149013e032c85c91270cdd00a60468665003a00ac00583a903360eac0f8834b0a560e3a009c1af06a217bc098870707260ccc38084a4800b006c005815f011a0d440158007000a01d401c80130bde17d437e8703041e0ce40eb85cc8027002c015808d000e1a9c01480130016057c1d4808d000e069c703844c8073002c03a83510056023400389ab07263c7c0d380b91daa07dc01786a68037002c0af808d0cca0074015800708de049400d800500ea373c38984f71ba603f438283c2800b00141e8401b8016057c092846f003602340158007007200142fc86a50c8a00fc1d4819b01520a2c833403f811a002c0af846f024a00e400280070bf21a94322860b003613cc0468665003a00ac15a8427090a0fba01cc08d0c6a18bc00583510056001c03a84f701fa451c1df8dbf1b8e00fc01780390292372c1678043832a372201fc08d0016001c6e1815f005602a40de81851b9900ee0878183090d00e60a58dc2806f047c09480b4806b022401a8a43008e02d439d8a1e806b1cdc0448a1e806304e460c402f80aa172c014c07b01ae154c0138055026e051c22d8665003a0ddc017877d005245f40e481d300be450402b82b704ba10aa014c02700f6035c22d802905d60d6c182803f060e1d5404180ef06a646c2017d18f20860a3a014c02704d2009c332801d00f601540a3845b00f9000604b8000803f0024226400f848a118c126400b82ce00260b0800380f6000c035815f00160a1c13f838300fe00240498099028200e400f80810bf213bc0078029045e1fb411c80bf02ea449404f8ffb0bc215f402186d9063e1c22014c00f02be0584001806b00160a1c03f80810072007c004813b0132024c13f84ef003600dc1c1866502f606ec0ae85110a1243a40b8868d00523f8a007c16100d6057c001800b050e01fc0408039003e002413f85f909de006c01b83830cca05041da843b02f61a7411880b08017057c001816102f201fc03580391d0a009c007800100760552004c161011a013c0af8161004e003c01c80311cda01247578079000601ac7428001003e06a403280531f1a168401780091da20c7c7c5801b02d214ec0a2832d0656021433281711f261b7c10681e305da002c42440318092057c0018161004e003c01c804f00d63a1400081a900ca0c7c7c5801b003e014c29d8009028a0cb41958085006a19940b880311cde392473885a10dbe06cc0f18e65109243343f487df1cd500d6013812d08da03ea018c049009e058400f800302be009c007803900d63a140d4806500a60334758831f1f16006c018853b00120514196832b010a19940b88eb50dbe189c01a87e3076e3ab2032ce691f060334755404f800614ec004814506560124035815f04fe0cbc0b08039003e0cb404282870d1a093c316869721ba13cc0278f8b219a0194338808f005206ec1cb406582be05840018027001205ac0358287003e13cc024853b00720514195832d010a18b40278f8b003600dc13f832f0d1a093c1a0800f0fc6160c0d4836b0a260e240ae91650fad013e0138309063e3a4c277876b222a41441ed815c8093057c001853b02c200e400f806b001205ac0a2832d065602141a08e85004e003c0a88065076e01242c18e5b0822013c14382350cca18b4279808706120074277801b006e0dac1c487d709c604cc087817c809f057c0b0800300d600e4742801f00ca160c208853b076e00240248151028a0cac1968409011a0684352804f010e0c7c10f406582a2000c29d8009028a0cb400f803902c220a4045843f0a2e03b4048841300c90246029809e8117000c0b0882902a2057c29d8039003e01ac004816b028a0cb419580851d0a009c00783b5012200040aa809502da022a04ac15f00d605840018039004e002429d8145065a0cac00f808502a220a41da8091066205641738175095203e404540919d0a0a1c13f86970c4608d4043831f203d02168688f61073609041db808504fe023c0a880ed02e9023e013815d037621a40474085804e40fc045400982c202340018161003e00241d981fd08820b141db906f020204f40358039004e14ec0af80851ec2110c28d80910196055c0629019047a17e40a7409184fe0e0c80c822f02b902161d983b70202039c07282c520de0ed401386230bf2021428a815902b61f740188233010e023e184831f1d25021e06082fe810b009c00782e7066e0574657827f046a32fc2ed87c2801303bc01c8003048205e404082c503fa057c0018161007201ac742801f004e003c00485f909de027c8668efa8013057c0b0800300fe18b401c806b003e009c0078697013e13bc00d8ffb0b1217840048301006e04d42454037806e0cea040c4f3003d01ae01c81610006027403582410c6a0232035c0030072007c08d809d09120edc1d9906f204e05e435c86350dca4604042401f82c2057c001806b0352046c0778027003e072c0ec812d04ca085435c8245089e062200fc16102be000c03581a9004e) (ReplayFast.packedGroup 6 0x7c438090c50df60054000801d0046038455e85290069008e00086fb001e001c25e804d01de0024005810d03e212742f4801d0a4e12cc40b87f500ea008a026c04d099e3e6c0958ed6809b3e8c0958edc807b022403b4035893a17a417d81e5006a12cc40b87f500461f8402e90ad00ad008e03b84cf004500d6077812b00ae396406e4031805e1bec38085e9002a001c00e800f0016002486284bd021a01340f88a9d1552079424e80630a4e00c440b818f0966136454040318fea27040ed81dc805b1cdc55e4029805a00a2017c001004e007403d809f002a001c007800b097a00bc014812b00be00dc85a805d001200c490f8007012500c60238031022e00ce7da81b91ef500c60868ac50e6e2a7a017c035005a043400489c703b62aca016c08300da3c1a00ac1030002001c00e800f0016009c004802d013e1c0437d81ff00ee00540178db91c3212bc0f887271c6a430c7e18049029a1c4c61a402f803a001c000802d004e037401a802f0025005601380dd002a0494839906f00ce12f4814837f006600f401a802f805e076c018403d81ba0c547128e19022e01c2019c285002611ea016c00f001200544344001803a002c0488027000205bc8108749006600240304001803a01d40168001004e024400e800b012a00f434e40958002009c048801d0016025401ec03d1ea9025600e80010016136c80f802d004e0004353800f00a6012c00e800b00a1022e083807d0539014611b85df0cc642242bf80ba805b007403a802c806f07f485a402d800200b40288091004e0074003800f001600cc09d844103fa002416e80c3097a1204049803701150146013800100830074001403d808a00f2016c001003a003c00584db014e0d641e080b3005900f600180328003002400e800b004e00f400091b4807b002c01e80612122009c00e91b50082136c08486fb000e003c25e805703ca0144749829d1b89024e086801a8123003c005801d0101023e007801d0bad02363268db5038636ea021c0431b95022606e864d0112010a000c00d00010226267812b1b6d020e0e181951e1d01860078015003a002c8da806080db01b4014407d822e07640138e2480f305c417d403b821a00ea037c04f0bba0322030c0270005016e26780379b9a06946e5403380fa020c326812b1b9a06946e44003801e021c3f3800b011200dc0f684db000638c40a18795037e0bb40414003810e1f9c0058089006e07b426d80031c4e377413b81b301060bb46f64003810e1f9c02d8049006e07b433e805302e6002c044808d00fa136c08b81a51bc200cc2d2806f01060a9c03c86030cc2365c04d801103d201840c08da90f12033400140798e120bcc3ad406f810e1f9c00584db1bc2014c02d817300920224046803703da01f408183010e0a0c640998fc31c7e1dbc38982a91f961564037405b810e01e402d4001800230f41de4001987a418c0618f550001023626d808c806f002c043808909b601e41de86611eaa00dc046c1ad027a02ca01bc69d011a001c08d8287006d023618c82cc8117364c71280cd1b4902260078009024901fe217912080bf01fc02f4087a06e49a404f4085997e070c65a40438086371a041ce0f1c1a0694708407b80f6037a039c0731c0101ee03d819503863e9a03dcf9f034a3e6a039cdfd032a37fa037c00915150126041804f0092009c08c806f1c52003c37d817300f601cc2678dce81070124013811900de002c810406f804e01247148e33034a38ea024c02700de01240748e3a80df003c2eb404980de387471d85af0bae406c0068049078101be70e80830092136c2f4908300dd020e0058081a0260f4c2be81b080ff01fc0d281c31dad01fe77081951db501f608a8db880f7002c00791b500f3002400a403980ea01e401380391c5d01e603a8e4080ef080471c40258e0217d4012405f80be3b8a036c1a51e1501ae6e58dc703863732032ce3f01e2388202fcedf033e3b6201ac1d903a200d2000c1630001016e055800080b31eec0004057a486000202ac5550001014e2988000809f14b4000404b8ac20002024c4e7000100fe7118e390386390201cc1a51c7100de3528153024206ac0bb804b066900be18a8a20805704340268737153100a67848f0d033e3c4a013c5650001007e03a801d89ea000200dc0f70389004e09480370069003e2768000801713c4000400782ca0002002c6e922f5000e40782c68003009c001808d0016001400380010b9609a418240018006023400580050056001c33285cb003a109c03680008007023433282d3003a002c00180050056001c009800f01f6033c000401380160014015808d000e016409f8000801f002c0468007001e0dec1a983930602004c33282d3003a0014015836f02161544056918f0b7e1df43c080ef0ff21d9c8c1801b00b60d5c8fd80d280370dbc8c7877f0f82023433282d3003a004c1a681370efa01dc3d985510016001c007837b06a60e4c180810b051612c415b82df039e07342e780e28027000c002802b05f20d6c175836f231e1dfc27182c0801f003c00f808d0016001c2e5800f000a004c00482f88027006c015800f0016066c0468665003a004c003815f018e017c67581ee8037002c00781de80270014102400f800a08140468665002600740a380c70346002c017802b000e)) (q (ReplayFast.packedGroup 5 0xb44002801d001e001c005800d1eaa0044009802700021c1c026806a8027009c00087070081004601380010e0e0074007831b010e10a403a803b00d5003600e800f001a404a003c005003e009c00e80010e0e027c0058f55008a409403f90af001e012c0088461075e4052002c01f00021c1c00e80270092001433b82d4800b003c002802700021c1c214801d00921c1405a807d19161c4c71f8e37034a38b2002c00f05a20074007800b000a020400e80490cfa009c00087050e0e049c3898064800b0074024802700021c14383800b0122001471880651c3219dc389821b00c63252002c01d00021bfc0138707007e012400788450e0a01bc934806b1c6201946f780691c6a166c0f34001804e003c00e80150bae000400f80dd062a00540078005003a00042eb801f01ba001c25e819d00fa084a002c019008e005c0028067001e0bc400e8001002a175c00f870103fe037400384bd0df6004c18a801b0e26012426180090149006e51580211859006600a80050bb20074000800f0bae007c38081ff01ba001c25e905300923f0c3898481062a01f46164005803a000400780150bae005c00f80dd0df61c04009800700160064002902905ee03ac19680b700360c54189912e8037013c2f784c31f8e0e6200cc01d0002005400f86fb0e02004c003800b06660cac1bf80b7003203ac00d82850902048c039401b802a1bec009804f000217bc2618fc70049006637a8203103e18d434b8eb300e5005e00e8075003a003c00a85d70002010c37d8007097a00f4007801d002a175c0008007097a1c04862810d002604ec00480590482022c28b81050986006a00ac0130002001c00e800f0016005404f8113108a12f4934806b02560434087808d20263c8c00c800d0276002401f82fb0e12134c02c81f11526133414e8a990d6e10340ec8529197615a200ac0150002007400782d1000600a200ac00f05a2003c00e80010026001c005807b0256017c01b921f002a017409d8009097a0904026807b020601e4083829d022e07640194015803a000403d812b216a017a009c053004e005c017801d001e00544228001005a044c009874a802f00d400e800f002a002c0118055002d008e0238031004600740078015000e3c8c42282fb097a043c01584bc805f0074007802e809b024c06a4035803a009c00a800f0002175c1688085197900c600a801d24d100be2eb8014805b3d5c00a4023803a003c00a8001011e0b44013806a802b00740008015004e008c03a8042804700c40178701000e0074007800b0012431425e810d03e2008c031802c804700bc01380090016003c00384bd021a) (q (ReplayFast.packedGroup 2 0x74001802700021c1c00280750dfe00fc83b87271c79001600087070006009c00e81f48007002c00e80010e0e009c0028075008e1bfc00780810072136c00180090e4e00346ee8e271c56012c0de8dff10de001c93040098012003602d8428801319a46ee4007809e0142002c0010e0a43140048007001e) (ReplayFast.packedGroup 1 0x4e000437f8707003a000c03a803f000e001409781c30e4e387a002c01d001e41dc0024007801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30189 : (runProg 6 (evenMask 217) (s30189,get4 s30189 0) p30189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [12] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h72 h76 h78 h80 h84 h103 h108 h124 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30189 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3679,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1134,(R Z4831 u72 72),Z1134,Z1134⟩,⟨Z1860,Z5694,Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z6821 u4 4),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3877,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5236,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2050,(R Z5823 u103 103),Z2050,Z2050⟩,⟨(R u64 Z2857 64),Z7041,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4356,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1413,(R Z5456 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z6204,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7341,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z908,Z4616,Z908,Z908⟩,⟨(R u93 Z1591 93),Z5570,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z6656,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7634,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R (R Z4851 u72 72) u103 103),Z1167,Z1167⟩,⟨Z1940,Z5721,Z1940,Z1940⟩,⟨Z2762,(R Z6845 u4 4),Z2762,Z2762⟩⟩,⟨⟨Z300,(R Z4012 u72 72),Z300,Z300⟩,⟨Z1304,Z5261,Z1304,Z1304⟩,⟨(R u109 Z2115 109),(R Z5956 u4 4),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2889,Z7091,Z2889,Z2889⟩⟩,⟨⟨(R Z559 u76 76),Z4426,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1469 29),Z5489,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z6372,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3207 u128 128),Z7493,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z981,Z4675,Z981,Z981⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5602,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R Z6736 u4 4),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3531,Z7692,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z4872 u72 72),Z1193,Z1193⟩,⟨Z1973,Z5748,Z1973,Z1973⟩,⟨Z2783,(R Z6872 u4 4),Z2783,Z2783⟩⟩,⟨⟨(R Z347 u72 72),Z4198,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1349,(R Z5287 u103 103),Z1349,Z1349⟩,⟨(R u108 Z2178 108),(R Z6012 u4 4),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z2967 u60 60),Z7150,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4514,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1500,Z5522,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6460,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3284 64),Z7522,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u20 Z1007 20),(R Z4773 u72 72),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1762,Z5633,Z1762,Z1762⟩,⟨Z2575,(R Z6766 u4 4),Z2575,Z2575⟩,⟨Z3575,Z7833,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3842,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1209,(R Z4899 u72 72),Z1209,Z1209⟩,⟨Z2033,(R Z5791 u103 103),Z2033,Z2033⟩,⟨(R (R Z2838 u103 103) u127 127),Z6955,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z429,Z4236,Z429,Z429⟩,⟨Z1382,Z5426,Z1382,Z1382⟩,⟨(R u108 Z2225 108),Z6092,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3017 63),Z7259,(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4546,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5544,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z6548,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨Z3392,Z7552,Z3392,Z3392⟩⟩,⟨⟨Z1096,(R Z4809 u72 72),Z1096,Z1096⟩,⟨Z1821,Z5665,Z1821,Z1821⟩,⟨(R u113 Z2615 113),(R Z6800 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3688,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1142,(R Z4836 u72 72),Z1142,Z1142⟩,⟨(R u108 Z1864 108),Z5703,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2731,(R Z6827 u4 4),Z2731,Z2731⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨Z1254,Z5243,Z1254,Z1254⟩,⟨Z2055,(R Z5830 u103 103),Z2055,Z2055⟩,⟨Z2867,Z7059,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z517 12),Z4374,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u20 Z1418 20),Z5460,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2313 109),Z6252,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7354,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z929,(R Z4631 u103 103),Z929,Z929⟩,⟨(R Z1627 u16 16),Z5577,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),Z6676,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,Z7641,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1173,(R Z4855 u72 72),Z1173,Z1173⟩,⟨Z1947,(R Z5727 u103 103),Z1947,Z1947⟩,⟨Z2769,(R Z6851 u4 4),Z2769,Z2769⟩⟩,⟨⟨Z307,(R Z4023 u72 72),Z307,Z307⟩,⟨Z1327,Z5266,Z1327,Z1327⟩,⟨(R u109 Z2128 109),(R Z5976 u4 4),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z7101,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z563 u76 76),Z4451,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5495,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2335 45),Z6396,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u63 Z3217 63) 64),Z7503,(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R Z985 u84 84),Z4688,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1729,Z5612,Z1729,Z1729⟩,⟨(R u49 Z2532 49),(R Z6742 u4 4),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3539,Z7706,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨Z1197,(R (R Z4878 u72 72) u103 103),Z1197,Z1197⟩,⟨Z1978,Z5759,Z1978,Z1978⟩,⟨(R u63 Z2796 63),Z6889,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4210,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1355,Z5293,Z1355,Z1355⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨(R u124 Z2976 124),Z7205,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4521 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1505 29),Z5527,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),Z6480,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3320,Z7527,Z3320,Z3320⟩⟩,⟨⟨Z1042,(R Z4777 u72 72),Z1042,Z1042⟩,⟨Z1788,Z5639,Z1788,Z1788⟩,⟨(R u49 Z2579 49),(R Z6770 u4 4),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z1213 20),Z5215,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2038,Z5797,Z2038,Z2038⟩,⟨Z2843,Z6971,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z446 65),Z4246,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,Z5433,Z1388,Z1388⟩,⟨(R u108 Z2270 108),Z6120,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 Z3029 124),Z7308,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4560 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5551 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z6564,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3397,Z7559,Z3397,Z3397⟩⟩,⟨⟨Z1114,(R Z4817 u72 72),Z1114,Z1114⟩,⟨(R (R Z1842 u4 4) u44 44),Z5673,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨Z2628,(R Z6807 u4 4),Z2628,Z2628⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,(R (R Z4841 u72 72) u103 103),Z1146,Z1146⟩,⟨(R u109 Z1905 109),Z5711,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,(R Z6833 u4 4),Z2749,Z2749⟩⟩,⟨⟨(R u78 Z281 78),(R Z3983 u72 72),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1266 29),Z5249,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2073,Z5843,Z2073,Z2073⟩,⟨Z2873,Z7066,Z2873,Z2873⟩⟩,⟨⟨Z531,Z4396,Z531,Z531⟩,⟨(R u12 Z1425 12),Z5471,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2318 109),Z6272,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z7368,Z3158,Z3158⟩⟩,⟨⟨(R Z933 u84 84),(R Z4642 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u80 Z1649 80),Z5588,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2516 113),(R Z6720 u4 4),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,Z7663,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1178,(R Z4862 u72 72),Z1178,Z1178⟩,⟨Z1962,Z5733,Z1962,Z1962⟩,⟨Z2774,(R Z6857 u4 4),Z2774,Z2774⟩⟩,⟨⟨Z314,(R Z4034 u72 72),Z314,Z314⟩,⟨Z1333,Z5275,Z1333,Z1333⟩,⟨(R Z2157 u44 44),(R Z5988 u4 4),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2934 113),Z7112,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4462,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1488 93),Z5504,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6420,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7512,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u20 Z991 20),Z4702,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1736,Z5619,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R Z6746 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,Z7754,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3811,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1201,(R Z4884 u72 72),Z1201,Z1201⟩,⟨Z1996,Z5772,Z1996,Z1996⟩,⟨(R u63 Z2805 63),Z6921,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z369,Z4219,Z369,Z369⟩,⟨Z1359,Z5299,Z1359,Z1359⟩,⟨(R Z2211 u44 44),Z6056,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z2985 124),Z7230,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4530,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),(R Z5534 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2397 45),Z6504,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3333,Z7535,Z3333,Z3333⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4782 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1811,Z5648,Z1811,Z1811⟩,⟨(R u49 Z2591 49),(R Z6775 u4 4),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3613⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3856,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1218 20),Z5220,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2042,Z5803,Z2042,Z2042⟩,⟨Z2847,Z6980,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z462 12),Z4316,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1400,Z5438,Z1400,Z1400⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6132,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3045,Z7312,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4576,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5557,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2496 49),Z6588,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3433,Z7570,Z3433,Z3433⟩⟩,⟨⟨Z1119,(R Z4821 u72 72),Z1119,Z1119⟩,⟨(R u108 Z1849 108),Z5678,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2660,(R Z6812 u4 4),Z2660,Z2660⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1151,(R Z4845 u72 72),Z1151,Z1151⟩,⟨Z1925,(R Z5717 u103 103),Z1925,Z1925⟩,⟨Z2756,(R Z6840 u4 4),Z2756,Z2756⟩⟩,⟨⟨(R u78 Z291 78),(R Z3998 u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1287 93),Z5256,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2082 u72 72),Z5855,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2882,Z7085,Z2882,Z2882⟩⟩,⟨⟨Z555,Z4408,Z555,Z555⟩,⟨(R u124 Z1443 124),(R Z5482 u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2323 109),Z6356,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3201,Z7489,Z3201,Z3201⟩⟩,⟨⟨(R u20 Z944 20),Z4655,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5596,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6726 u4 4),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3514,Z7683,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3761,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,(R (R Z4868 u72 72) u103 103),Z1184,Z1184⟩,⟨Z1967,Z5739,Z1967,Z1967⟩,⟨Z2778,(R Z6861 u4 4),Z2778,Z2778⟩⟩,⟨⟨Z323,(R Z4043 u72 72),Z323,Z323⟩,⟨Z1343,Z5280,Z1343,Z1343⟩,⟨(R Z2162 u44 44),(R Z5996 u4 4),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2952,Z7122,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4492,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1493 93),Z5516,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),Z6444,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z7517,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4716,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1755,(R Z5626 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2556 113),(R Z6756 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3569,Z7803,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3821,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1205,(R Z4890 u72 72),Z1205,Z1205⟩,⟨Z2003,Z5781,Z2003,Z2003⟩,⟨Z2820,Z6950,Z2820,Z2820⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z4230,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1370,Z5308,Z1370,Z1370⟩,⟨(R u108 Z2219 108),Z6072,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2997,Z7249,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z759 80),Z4536,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5538,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6528,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3373,Z7541,Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4804 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1815,Z5656,Z1815,Z1815⟩,⟨(R u113 Z2605 113),(R Z6794 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1231,Z5229,Z1231,Z1231⟩,⟨Z2046,Z5812,Z2046,Z2046⟩,⟨Z2852,Z7012,Z2852,Z2852⟩⟩,⟨⟨Z495,Z4336,Z495,Z495⟩,⟨Z1409,Z5449,Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z6152,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3082 124),Z7321,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z883,Z4599,Z883,Z883⟩,⟨(R u93 Z1580 93),(R Z5562 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2502 49),Z6612,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3439,Z7582,Z3439,Z3439⟩⟩,⟨⟨Z1127,(R Z4827 u72 72),Z1127,Z1127⟩,⟨(R u108 Z1855 108),Z5688,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u124 Z2671 124),(R Z6816 u4 4),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,(R Z4832 u72 72),Z1137,Z1137⟩,⟨(R u108 Z1861 108),Z5696,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2713 113),(R Z6823 u4 4),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨(R Z1251 u72 72),Z5238,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2051,(R Z5824 u103 103),Z2051,Z2051⟩,⟨(R u64 Z2858 64),Z7054,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z6212,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3093 124),Z7344,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z926,(R Z4624 u103 103),Z926,Z926⟩,⟨(R u93 Z1593 93),Z5572,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2509 113),Z6660,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,Z7635,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1169,(R Z4852 u72 72),Z1169,Z1169⟩,⟨Z1941,Z5723,Z1941,Z1941⟩,⟨Z2763,(R Z6846 u4 4),Z2763,Z2763⟩⟩,⟨⟨Z303,(R Z4016 u72 72),Z303,Z303⟩,⟨Z1307,Z5262,Z1307,Z1307⟩,⟨(R u109 Z2116 109),(R Z5960 u4 4),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2890 u128 128),Z7093,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z560 u76 76),Z4432,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1470 29),Z5490,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),Z6380,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3208 u128 128),Z7495,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z982,Z4676,Z982,Z982⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5603,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6737 u4 4),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3533,Z7695,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,(R Z4874 u72 72),Z1194,Z1194⟩,⟨Z1974,(R Z5753 u103 103),Z1974,Z1974⟩,⟨Z2785,(R Z6876 u4 4),Z2785,Z2785⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4202,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1350,(R Z5288 u103 103),Z1350,Z1350⟩,⟨Z2180,(R Z6016 u4 4),Z2180,Z2180⟩,⟨(R Z2968 u60 60),Z7165,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4515,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1501 29),(R Z5524 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2384 45),Z6464,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,Z7523,Z3317,Z3317⟩⟩,⟨⟨(R u20 (R Z1010 u4 4) 20),(R Z4774 u72 72),(R u20 (R Z1010 u4 4) 20),(R u20 (R Z1010 u4 4) 20)⟩,⟨Z1763,Z5634,Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z6767 u4 4),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3578,Z7835,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1210,Z5208,Z1210,Z1210⟩,⟨Z2034,(R Z5792 u103 103),Z2034,Z2034⟩,⟨(R (R Z2839 u103 103) u127 127),Z6957,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4238,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1383,Z5427,Z1383,Z1383⟩,⟨Z2235,Z6096,Z2235,Z2235⟩,⟨(R u63 Z3018 63),Z7266,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 Z813 80),Z4547,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1553,Z5546,Z1553,Z1553⟩,⟨(R u108 (R u80 Z2474 80) 108),Z6552,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨Z3393,Z7553,Z3393,Z3393⟩⟩,⟨⟨Z1107,(R Z4811 u72 72),Z1107,Z1107⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R u113 Z2616 113),(R Z6801 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1143,(R Z4838 u72 72),Z1143,Z1143⟩,⟨Z1867,Z5708,Z1867,Z1867⟩,⟨Z2734,(R Z6829 u4 4),Z2734,Z2734⟩⟩,⟨⟨(R Z269 u14 14),Z3884,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u29 Z1255 29),Z5245,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2056,(R Z5833 u103 103),Z2056,Z2056⟩,⟨Z2869,Z7060,Z2869,Z2869⟩⟩,⟨⟨(R u12 Z518 12),Z4378,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u12 Z1419 12),Z5462,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2314 109),Z6256,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7356,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4632 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u80 Z1638 80),Z5579,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2513 113),Z6684,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,Z7658,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z1174,(R Z4857 u72 72),Z1174,Z1174⟩,⟨Z1948,(R Z5728 u103 103),Z1948,Z1948⟩,⟨Z2771,(R Z6852 u4 4),Z2771,Z2771⟩⟩,⟨⟨Z308,(R Z4030 u72 72),Z308,Z308⟩,⟨Z1328,(R Z5269 u103 103),Z1328,Z1328⟩,⟨Z2133,(R Z5980 u4 4),Z2133,Z2133⟩,⟨(R u113 Z2921 113),Z7107,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4452,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1484 93),Z5497,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2337 45),Z6404,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7504,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4694,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1730,Z5613,Z1730,Z1730⟩,⟨(R u113 Z2549 113),(R Z6743 u4 4),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3540,Z7725,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z88,Z88⟩,⟨Z1198,(R (R Z4879 u72 72) u103 103),Z1198,Z1198⟩,⟨Z1983,(R Z5764 u103 103),Z1983,Z1983⟩,⟨Z2797,Z6890,Z2797,Z2797⟩⟩,⟨⟨Z356,Z4211,Z356,Z356⟩,⟨Z1356,Z5294,Z1356,Z1356⟩,⟨Z2203,Z6036,Z2203,Z2203⟩,⟨Z2982,Z7206,Z2982,Z2982⟩⟩,⟨⟨(R Z746 u16 16),(R Z4522 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),Z5530,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6488,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3325,Z7531,Z3325,Z3325⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4778 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1789,Z5641,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R Z6771 u4 4),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3850,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1215,Z5216,Z1215,Z1215⟩,⟨Z2039,Z5798,Z2039,Z2039⟩,⟨Z2844,Z6973,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z447 65),Z4247,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1391,Z5434,Z1391,Z1391⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6121,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3033 124),Z7309,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4571,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5552,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2493 49),Z6572,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3399,Z7567,Z3399,Z3399⟩⟩,⟨⟨Z1116,(R (R Z4818 u72 72) u103 103),Z1116,Z1116⟩,⟨(R (R Z1844 u4 4) u44 44),Z5674,(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R u20 Z2644 20),(R Z6808 u4 4),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1147,(R Z4842 u72 72),Z1147,Z1147⟩,⟨(R u109 Z1906 109),Z5712,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,(R Z6835 u4 4),Z2750,Z2750⟩⟩,⟨⟨(R u78 Z282 78),(R Z3990 u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1267 29),(R Z5250 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5845,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2876,Z7082,Z2876,Z2876⟩⟩,⟨⟨Z550,Z4402,Z550,Z550⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5474,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2319 109),Z6280,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3169 64),Z7371,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z934,(R Z4643 u103 103),Z934,Z934⟩,⟨(R Z1654 u128 128),Z5589,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2517 113),(R Z6722 u4 4),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3508,Z7665,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1179,(R Z4863 u72 72),Z1179,Z1179⟩,⟨Z1963,Z5734,Z1963,Z1963⟩,⟨Z2775,(R Z6858 u4 4),Z2775,Z2775⟩⟩,⟨⟨Z320,(R Z4035 u72 72),Z320,Z320⟩,⟨Z1335,(R Z5277 u103 103),Z1335,Z1335⟩,⟨(R Z2158 u44 44),(R Z5989 u4 4),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2939 113),Z7114,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),Z4464,(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1489 93),Z5510,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z6428,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z7513,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u20 Z993 20),Z4703,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1749,Z5620,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z6753 u4 4),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,Z7761,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1202 20),(R Z4885 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1999,Z5774,Z1999,Z1999⟩,⟨(R u63 Z2807 63),Z6947,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R Z4222 u103 103),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1360,Z5301,Z1360,Z1360⟩,⟨(R Z2212 u44 44),Z6060,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z2987 124),Z7238,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4532,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5535,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6512,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3335,Z7536,Z3335,Z3335⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4799 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),Z5653,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),(R Z6776 u4 4),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3861,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1219 20),Z5224,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2043,Z5805,Z2043,Z2043⟩,⟨(R u64 Z2849 64),Z6982,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z473 12),Z4322,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1406,Z5439,Z1406,Z1406⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6136,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R Z3051 u127 127),Z7314,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4584,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5559 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2497 49),Z6592,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3434,Z7572,Z3434,Z3434⟩⟩,⟨⟨Z1121,(R Z4822 u72 72),Z1121,Z1121⟩,⟨Z1851,(R Z5682 u103 103),Z1851,Z1851⟩,⟨(R u124 Z2662 124),(R Z6813 u4 4),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R Z4847 u72 72),Z1154,Z1154⟩,⟨Z1930,Z5718,Z1930,Z1930⟩,⟨Z2757,(R Z6842 u4 4),Z2757,Z2757⟩⟩,⟨⟨Z292,(R Z4002 u72 72),Z292,Z292⟩,⟨(R u93 Z1292 93),Z5258,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2083,Z5858,Z2083,Z2083⟩,⟨Z2885,Z7086,Z2885,Z2885⟩⟩,⟨⟨Z556,Z4414,Z556,Z556⟩,⟨(R u124 Z1446 124),(R Z5483 u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2325 109),Z6360,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,Z7490,Z3202,Z3202⟩⟩,⟨⟨Z962,Z4656,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5598,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z6732 u4 4),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,Z7688,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1187,(R Z4869 u72 72),Z1187,Z1187⟩,⟨Z1969,Z5741,Z1969,Z1969⟩,⟨Z2780,(R Z6869 u4 4),Z2780,Z2780⟩⟩,⟨⟨Z325,(R Z4044 u72 72),Z325,Z325⟩,⟨Z1344,Z5281,Z1344,Z1344⟩,⟨Z2171,(R Z5997 u4 4),Z2171,Z2171⟩,⟨Z2953,Z7124,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4494,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u93 Z1495 93),Z5517,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6449,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z7518,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4769 u72 72),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1759,(R Z5627 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2557 113),(R Z6758 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3570,Z7804,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1206 20),(R Z4892 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2030,Z5784,Z2030,Z2030⟩,⟨(R (R Z2834 u103 103) u127 127),Z6951,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z4232,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1376,Z5420,Z1376,Z1376⟩,⟨(R u108 Z2220 108),Z6080,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2999,Z7251,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z760 80),Z4538,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u93 Z1533 93),Z5540,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,Z6533,Z2435,Z2435⟩,⟨Z3375,Z7542,Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4806 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6795 u4 4),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,Z5230,Z1236,Z1236⟩,⟨Z2047,(R Z5817 u103 103),Z2047,Z2047⟩,⟨Z2853,Z7014,Z2853,Z2853⟩⟩,⟨⟨(R u78 Z502 78),Z4350,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1410,Z5452,Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z6156,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7330,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨(R u20 Z894 20),Z4603,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1581 93),(R Z5564 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),Z6616,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,Z7597,Z3460,Z3460⟩⟩,⟨⟨Z1128,(R Z4828 u72 72),Z1128,Z1128⟩,⟨Z1857,Z5689,Z1857,Z1857⟩,⟨(R Z2677 u84 84),(R Z6818 u4 4),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3683,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1139,(R Z4833 u72 72),Z1139,Z1139⟩,⟨(R u108 Z1862 108),Z5698,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2714 113),(R Z6824 u4 4),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z250,Z3880,Z250,Z250⟩,⟨(R (R Z1252 u72 72) u84 84),Z5241,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2053,(R Z5826 u103 103),Z2053,Z2053⟩,⟨Z2859,Z7055,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z513 12),Z4364,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u20 Z1415 20),Z5458,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2308 45),Z6216,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u108 Z3094 108) 124),Z7345,(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z927,(R Z4626 u103 103),Z927,Z927⟩,⟨Z1606,Z5573,Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6664,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,Z7637,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1170,(R Z4853 u72 72),Z1170,Z1170⟩,⟨Z1943,(R Z5725 u103 103),Z1943,Z1943⟩,⟨Z2764,(R Z6848 u4 4),Z2764,Z2764⟩⟩,⟨⟨Z304,(R (R Z4017 u72 72) u103 103),Z304,Z304⟩,⟨Z1315,Z5263,Z1315,Z1315⟩,⟨(R u109 Z2121 109),(R Z5964 u4 4),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2891 u128 128),Z7095,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z561 u76 76),Z4435,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1473 29),Z5492,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6384,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3209,Z7501,Z3209,Z3209⟩⟩,⟨⟨(R Z983 u84 84),Z4686,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1712,Z5604,Z1712,Z1712⟩,⟨(R u49 Z2529 49),(R Z6739 u4 4),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3536,Z7697,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,(R (R Z4876 u72 72) u103 103),Z1195,Z1195⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨Z2787,(R Z6879 u4 4),Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4206,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1353,(R Z5290 u103 103),Z1353,Z1353⟩,⟨Z2182,(R Z6020 u4 4),Z2182,Z2182⟩,⟨(R Z2970 u60 60),Z7174,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4516,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1502 29),Z5525,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6472,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3318,Z7525,Z3318,Z3318⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z4775 u72 72),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1765,Z5636,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z6768 u4 4),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3579,Z7844,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3845,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1211,Z5209,Z1211,Z1211⟩,⟨Z2035,(R Z5794 u103 103),Z2035,Z2035⟩,⟨Z2840,Z6959,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z4239,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1384,Z5429,Z1384,Z1384⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R Z3023 u60 60),Z7285,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4548,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1554 29),Z5547,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z6556,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3394,Z7554,Z3394,Z3394⟩⟩,⟨⟨Z1108,(R Z4815 u72 72),Z1108,Z1108⟩,⟨Z1830,Z5667,Z1830,Z1830⟩,⟨(R u113 Z2617 113),(R Z6803 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1144,(R Z4839 u72 72),Z1144,Z1144⟩,⟨Z1871,(R Z5709 u103 103),Z1871,Z1871⟩,⟨Z2742,(R Z6830 u4 4),Z2742,Z2742⟩⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨(R u29 Z1260 29),Z5247,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2068,Z5838,Z2068,Z2068⟩,⟨Z2870,Z7062,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z519 12),Z4384,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5468,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2315 109),Z6260,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7362,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4635 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u80 Z1640 80),Z5582,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2514 113),(R Z6713 u4 4),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z7661,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1175,(R Z4859 u72 72),Z1175,Z1175⟩,⟨Z1950,(R Z5730 u103 103),Z1950,Z1950⟩,⟨Z2772,(R Z6853 u4 4),Z2772,Z2772⟩⟩,⟨⟨Z309,(R Z4031 u72 72),Z309,Z309⟩,⟨Z1329,Z5272,Z1329,Z1329⟩,⟨Z2136,(R Z5981 u4 4),Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z7108,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),Z4454,(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u93 Z1485 93),Z5499,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2357 109),Z6412,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u63 Z3228 63),Z7506,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z988,Z4696,Z988,Z988⟩,⟨Z1733,Z5615,Z1733,Z1733⟩,⟨(R u113 Z2550 113),(R Z6744 u4 4),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3542,Z7733,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1199,(R (R Z4881 u72 72) u103 103),Z1199,Z1199⟩,⟨Z1984,(R Z5766 u103 103),Z1984,Z1984⟩,⟨(R u63 Z2801 63),Z6903,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z357,Z4212,Z357,Z357⟩,⟨Z1357,Z5296,Z1357,Z1357⟩,⟨Z2208,Z6048,Z2208,Z2208⟩,⟨(R u124 Z2983 124),Z7207,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4523 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1509 29),Z5532,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6496,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,Z7533,Z3326,Z3326⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4779 u72 72),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1799,Z5643,Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R Z6773 u4 4),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3595⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3852,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1216,Z5217,Z1216,Z1216⟩,⟨Z2040,Z5800,Z2040,Z2040⟩,⟨(R u64 Z2845 64),Z6974,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z455 u77 77),Z4248,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1394,Z5436,Z1394,Z1394⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6124,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 Z3034 124),Z7310,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4572,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5554,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),Z6580,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3410,Z7568,Z3410,Z3410⟩⟩,⟨⟨Z1117,(R Z4819 u72 72),Z1117,Z1117⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨(R Z2649 u60 60),(R Z6809 u4 4),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1148,(R Z4843 u72 72),Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z5713,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,(R Z6837 u4 4),Z2754,Z2754⟩⟩,⟨⟨Z283,(R Z3994 u72 72),Z283,Z283⟩,⟨(R u93 Z1281 93),Z5253,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5848,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2878,Z7083,Z2878,Z2878⟩⟩,⟨⟨Z551,Z4404,Z551,Z551⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5476,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2320 109),Z6352,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3176,Z7375,Z3176,Z3176⟩⟩,⟨⟨Z936,(R Z4644 u103 103),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6723 u4 4),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3510,Z7673,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1180,(R Z4864 u72 72),Z1180,Z1180⟩,⟨Z1964,Z5736,Z1964,Z1964⟩,⟨Z2776,(R Z6859 u4 4),Z2776,Z2776⟩⟩,⟨⟨Z321,(R Z4036 u72 72),Z321,Z321⟩,⟨Z1337,Z5278,Z1337,Z1337⟩,⟨(R Z2159 u44 44),(R Z5992 u4 4),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2942,Z7116,Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),Z4470,(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1490 93),Z5511,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z6432,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7514,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u20 Z994 20),Z4704,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1750,Z5621,Z1750,Z1750⟩,⟨(R u113 Z2554 113),(R Z6754 u4 4),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,Z7770,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1203,(R Z4887 u72 72),Z1203,Z1203⟩,⟨Z2001,Z5777,Z2001,Z2001⟩,⟨Z2810,Z6948,Z2810,Z2810⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),(R Z4224 u103 103),(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,⟨Z1368,Z5303,Z1368,Z1368⟩,⟨Z2215,Z6064,Z2215,Z2215⟩,⟨(R u124 Z2988 124),Z7244,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4534,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1530 93),Z5536,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2412 109),Z6520,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,Z7537,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4802 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),Z5654,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),(R Z6777 u4 4),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3866,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1220 20),Z5225,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2044,Z5807,Z2044,Z2044⟩,⟨Z2850,Z6986,Z2850,Z2850⟩⟩,⟨⟨(R u12 Z475 12),Z4326,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6140,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u124 Z3080 124),Z7315,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4592 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5560 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2499 49),Z6596,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3436,Z7576,Z3436,Z3436⟩⟩,⟨⟨Z1122,(R Z4824 u72 72),Z1122,Z1122⟩,⟨(R u108 Z1852 108),(R Z5683 u103 103),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u124 Z2665 124),(R Z6814 u4 4),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,(R Z4849 u72 72),Z1155,Z1155⟩,⟨Z1936,Z5719,Z1936,Z1936⟩,⟨Z2758,(R Z6843 u4 4),Z2758,Z2758⟩⟩,⟨⟨(R u78 Z293 78),(R Z4006 u72 72),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1293 93),Z5259,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),Z5864,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2887 u128 128),Z7087,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z557,Z4416,Z557,Z557⟩,⟨(R u124 Z1452 124),(R Z5484 u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6364,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R Z3205 u128 128),Z7491,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z979,Z4659,Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5599,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6734 u4 4),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z7689,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1190,(R Z4870 u72 72),Z1190,Z1190⟩,⟨Z1971,Z5743,Z1971,Z1971⟩,⟨Z2781,(R Z6870 u4 4),Z2781,Z2781⟩⟩,⟨⟨Z340,Z4194,Z340,Z340⟩,⟨Z1347,Z5283,Z1347,Z1347⟩,⟨(R u108 Z2176 108),(R Z6000 u4 4),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2964,Z7143,Z2964,Z2964⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4506,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u93 Z1497 93),Z5519,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6452,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7519,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4771 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1760,(R Z5628 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2558 113),(R Z6761 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,Z7808,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1207 20),(R Z4894 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2031,(R Z5789 u103 103),Z2031,Z2031⟩,⟨(R Z2835 u127 127),Z6953,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z406,Z4234,Z406,Z406⟩,⟨Z1380,(R Z5423 u103 103),Z1380,Z1380⟩,⟨(R u108 Z2223 108),Z6084,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3011 63),Z7255,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z776 u77 77),Z4539,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5542,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u64 Z2449 64),Z6536,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3382,Z7543,Z3382,Z3382⟩⟩,⟨⟨Z1091,(R Z4807 u72 72),Z1091,Z1091⟩,⟨Z1818,Z5659,Z1818,Z1818⟩,⟨(R u113 Z2613 113),(R Z6797 u4 4),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,Z5231,Z1242,Z1242⟩,⟨Z2048,(R Z5818 u103 103),Z2048,Z2048⟩,⟨(R u64 Z2854 64),Z7022,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z503 78),Z4351,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1411,Z5454,Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z6164,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3087 124),Z7332,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u20 Z895 20),Z4604,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1582 93),Z5567,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),Z6620,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7606,Z3462,Z3462⟩⟩,⟨⟨Z1131,(R Z4829 u72 72),Z1131,Z1131⟩,⟨(R u108 Z1858 108),Z5691,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u49 Z2682 49),(R Z6819 u4 4),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,(R Z4834 u72 72),Z1140,Z1140⟩,⟨Z1863,Z5700,Z1863,Z1863⟩,⟨(R u113 Z2719 113),(R Z6826 u4 4),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z259,Z3881,Z259,Z259⟩,⟨(R (R Z1253 u72 72) u84 84),Z5242,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2054,(R Z5828 u103 103),Z2054,Z2054⟩,⟨(R u64 Z2860 64),Z7057,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u12 Z516 12),Z4370,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u12 Z1416 12),Z5459,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6244,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7353,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z928,(R Z4628 u103 103),Z928,Z928⟩,⟨(R u64 Z1624 64),Z5575,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2511 113),Z6668,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7639,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1172,(R Z4854 u72 72),Z1172,Z1172⟩,⟨Z1945,(R Z5726 u103 103),Z1945,Z1945⟩,⟨Z2768,(R Z6850 u4 4),Z2768,Z2768⟩⟩,⟨⟨Z306,(R (R Z4018 u72 72) u103 103),Z306,Z306⟩,⟨Z1321,Z5264,Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R Z5968 u4 4),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2892 u128 128),Z7096,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4450,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1477 29),Z5494,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2334 45),Z6388,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7502,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z984 u84 84),Z4687,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨(R u49 Z2530 49),(R Z6740 u4 4),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3538,Z7699,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,(R (R Z4877 u72 72) u103 103),Z1196,Z1196⟩,⟨Z1976,Z5757,Z1976,Z1976⟩,⟨(R u63 Z2795 63),Z6887,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4208,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1354,Z5292,Z1354,Z1354⟩,⟨Z2187,(R Z6024 u4 4),Z2187,Z2187⟩,⟨(R u124 Z2973 124),Z7203,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z724,Z4519,Z724,Z724⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z6476,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,Z7526,Z3319,Z3319⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R (R Z4776 u72 72) u103 103),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1770,Z5638,Z1770,Z1770⟩,⟨(R u49 Z2578 49),(R Z6769 u4 4),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1212 20),Z5213,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2037,Z5796,Z2037,Z2037⟩,⟨Z2841,Z6966,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z441 65),Z4240,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1385,Z5432,Z1385,Z1385⟩,⟨(R u108 Z2269 108),Z6116,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 Z3028 124),Z7307,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4556,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),Z5549,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6560,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3395,Z7555,Z3395,Z3395⟩⟩,⟨⟨Z1111,(R Z4816 u72 72),Z1111,Z1111⟩,⟨(R (R Z1840 u4 4) u44 44),Z5670,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2626,(R Z6806 u4 4),Z2626,Z2626⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1145,(R Z4840 u72 72),Z1145,Z1145⟩,⟨(R u45 Z1873 45),Z5710,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2748,(R Z6831 u4 4),Z2748,Z2748⟩⟩,⟨⟨(R Z272 u14 14),(R Z3982 u72 72),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u29 Z1261 29),Z5248,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2070,Z5839,Z2070,Z2070⟩,⟨Z2872,Z7064,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z522 12),(R Z4390 u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u20 Z1424 20),Z5469,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2316 109),Z6264,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7364,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4636 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u80 Z1646 80),Z5587,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2515 113),(R Z6719 u4 4),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,Z7662,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1177,(R (R Z4860 u72 72) u103 103),Z1177,Z1177⟩,⟨Z1956,Z5732,Z1956,Z1956⟩,⟨Z2773,(R Z6854 u4 4),Z2773,Z2773⟩⟩,⟨⟨Z310,(R Z4032 u72 72),Z310,Z310⟩,⟨Z1330,Z5273,Z1330,Z1330⟩,⟨Z2156,(R Z5984 u4 4),Z2156,Z2156⟩,⟨(R u113 Z2933 113),Z7110,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),Z4455,(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5501,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z6416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u63 Z3229 63),Z7508,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u20 Z990 20),Z4701,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1735,Z5618,Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R Z6745 u4 4),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3543,Z7735,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3803,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,(R Z4883 u72 72),Z1200,Z1200⟩,⟨Z1987,Z5770,Z1987,Z1987⟩,⟨(R u63 Z2802 63),Z6918,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z363,Z4215,Z363,Z363⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨(R u124 Z2984 124),Z7209,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4527,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1527 93),Z5533,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6500,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3327,Z7534,Z3327,Z3327⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4780 u72 72),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1801,Z5645,Z1801,Z1801⟩,⟨(R u49 Z2590 49),(R Z6774 u4 4),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3854,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1217,Z5218,Z1217,Z1217⟩,⟨Z2041,Z5802,Z2041,Z2041⟩,⟨Z2846,Z6976,Z2846,Z2846⟩⟩,⟨⟨Z459,Z4314,Z459,Z459⟩,⟨Z1395,Z5437,Z1395,Z1395⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6128,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3035 124),Z7311,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4575,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5555,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2495 49),Z6584,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3432,Z7569,Z3432,Z3432⟩⟩,⟨⟨Z1118,(R Z4820 u72 72),Z1118,Z1118⟩,⟨(R u108 Z1846 108),Z5676,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u124 Z2659 124),(R Z6810 u4 4),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1149,(R Z4844 u72 72),Z1149,Z1149⟩,⟨Z1924,Z5715,Z1924,Z1924⟩,⟨Z2755,(R Z6839 u4 4),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z290 78),(R Z3996 u72 72),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1286 93),Z5254,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5853,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2879,Z7084,Z2879,Z2879⟩⟩,⟨⟨Z554,Z4406,Z554,Z554⟩,⟨Z1440,Z5479,Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6353,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3183 u61 61),Z7390,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u20 Z941 20),Z4651,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5594,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),(R Z6725 u4 4),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3512,Z7680,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1181,(R Z4866 u72 72),Z1181,Z1181⟩,⟨Z1966,Z5738,Z1966,Z1966⟩,⟨Z2777,(R Z6860 u4 4),Z2777,Z2777⟩⟩,⟨⟨Z322,(R Z4042 u72 72),Z322,Z322⟩,⟨Z1341,Z5279,Z1341,Z1341⟩,⟨(R Z2160 u44 44),(R Z5993 u4 4),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2946,Z7120,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4490,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1492 93),Z5512,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6440,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7516,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u20 Z996 20),Z4714,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1751,Z5623,Z1751,Z1751⟩,⟨(R u113 Z2555 113),(R Z6755 u4 4),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3568,Z7789,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1204,(R Z4889 u72 72),Z1204,Z1204⟩,⟨Z2002,Z5779,Z2002,Z2002⟩,⟨Z2817,Z6949,Z2817,Z2817⟩⟩,⟨⟨(R Z377 u16 16),Z4227,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1369,Z5305,Z1369,Z1369⟩,⟨(R u108 Z2217 108),Z6068,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2991,Z7248,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z758 80),Z4535,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),Z6524,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,Z7540,Z3339,Z3339⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4803 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R Z5655 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),(R Z6793 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3868,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1229,Z5228,Z1229,Z1229⟩,⟨Z2045,Z5809,Z2045,Z2045⟩,⟨(R u64 Z2851 64),Z6987,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z491 78),Z4332,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1408,Z5445,Z1408,Z1408⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6148,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u124 (R u108 Z3081 108) 124),Z7320,(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4595,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5561 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2500 49),Z6608,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3437,Z7580,Z3437,Z3437⟩⟩,⟨⟨Z1125,(R Z4826 u72 72),Z1125,Z1125⟩,⟨(R u108 Z1853 108),(R Z5685 u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2666,(R Z6815 u4 4),Z2666,Z2666⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R Z4850 u72 72),Z1158,Z1158⟩,⟨Z1937,Z5720,Z1937,Z1937⟩,⟨Z2760,(R Z6844 u4 4),Z2760,Z2760⟩⟩,⟨⟨(R Z296 u72 72),(R Z4007 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),(R Z5260 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2096 45),Z5922,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2888 u128 128),Z7089,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z558,Z4422,Z558,Z558⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5486 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2329,Z6368,Z2329,Z2329⟩,⟨(R Z3206 u128 128),Z7492,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z980,Z4668,Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6735 u4 4),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3530,Z7691,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1192,(R Z4871 u72 72),Z1192,Z1192⟩,⟨Z1972,Z5745,Z1972,Z1972⟩,⟨Z2782,(R Z6871 u4 4),Z2782,Z2782⟩⟩,⟨⟨Z343,Z4195,Z343,Z343⟩,⟨Z1348,(R Z5286 u103 103),Z1348,Z1348⟩,⟨(R u108 Z2177 108),(R Z6008 u4 4),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2965,Z7148,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4508,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5521,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2382,Z6456,Z2382,Z2382⟩,⟨(R u64 Z3280 64),Z7520,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u20 Z1004 20),(R Z4772 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1761,(R Z5630 u103 103),Z1761,Z1761⟩,⟨Z2574,(R Z6765 u4 4),Z2574,Z2574⟩,⟨Z3574,Z7810,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3830,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1208 20),(R Z4896 u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2032,(R Z5790 u103 103),Z2032,Z2032⟩,⟨(R (R Z2837 u103 103) u127 127),Z6954,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4235,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1381,Z5425,Z1381,Z1381⟩,⟨(R u108 Z2224 108),Z6088,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3016 63),Z7257,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4540,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u93 Z1535 93),(R Z5543 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6540,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3385,Z7544,Z3385,Z3385⟩⟩,⟨⟨Z1095,(R Z4808 u72 72),Z1095,Z1095⟩,⟨Z1819,Z5661,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z6798 u4 4),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5233,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2049,(R Z5821 u103 103),Z2049,Z2049⟩,⟨Z2856,Z7029,Z2856,Z2856⟩⟩,⟨⟨(R u78 Z504 78),Z4352,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1412,Z5455,Z1412,Z1412⟩,⟨(R u45 Z2301 45),Z6200,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7335,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨(R u20 Z896 20),Z4608,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u93 Z1590 93),Z5568,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6624,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,Z7625,Z3463,Z3463⟩⟩,⟨⟨Z1133,(R (R Z4830 u72 72) u103 103),Z1133,Z1133⟩,⟨(R u108 Z1859 108),Z5693,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2705 u61 61),(R Z6820 u4 4),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30189 ok30189)
