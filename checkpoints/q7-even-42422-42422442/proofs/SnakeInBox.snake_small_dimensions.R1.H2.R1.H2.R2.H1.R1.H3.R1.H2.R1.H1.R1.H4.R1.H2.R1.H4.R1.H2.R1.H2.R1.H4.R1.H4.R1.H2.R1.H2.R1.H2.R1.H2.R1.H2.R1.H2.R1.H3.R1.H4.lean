import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s28961 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568940011548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 9298077834343338311710) (lf 99517413531813) (lf 99517413531813)) (node (lf 57730333810761) (lf 1071971070926241872) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 135254426697816) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 918841538447507508) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971407) (lf 918844286689706056) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 8707610875103090622472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 860241) (lf 8560262128882793775160) (lf 860241) (lf 860241))) (node (node (lf 7748434236364146507923) (lf 105564660236312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813337) (lf 8265105215404137693238) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426915254295) (lf 7305586271203111387150) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248821441) (lf 9076843038133824847960) (lf 17248821441) (lf 17248821441))) (node (node (lf 48932092846103) (lf 7896017197248293535772) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564831) (lf 738675560972320788) (lf 1564831) (lf 1564831)) (node (lf 15101305037) (lf 7305739397988488773654) (lf 15101305037) (lf 15101305037)) (lf 3342663))) (node (node (node (lf 872488965) (lf 810734798842003486) (lf 872488965) (lf 872488965)) (node (lf 1324114369164140578) (lf 109962841096264) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 119310502125705) (lf 78074452492296) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 17181884534) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 123158187999299) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 900819992709759030) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114362766901390) (lf 8707754990291166740488) (lf 114362766901390) (lf 114362766901390)) (node (lf 16443547829) (lf 1153030369411907652) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339658901) (lf 864791194214252568) (lf 99516339658901) (lf 99516339658901)) (node (lf 864792845495992472) (lf 9298122893429356281928) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108004270019068102) (lf 7305658328797149446158) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326217) (lf 1153056760509939822) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007061) (lf 8265060165114212745244) (lf 119309428007061) (lf 119309428007061)) (node (lf 1728707) (lf 15570526312) (lf 1728707) (lf 1728707)) (node (lf 1585320401457348696) (lf 130852890460196) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 112163273637964) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 1008916278968844360) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443769480) (lf 1153002877594271752) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726059) (lf 1153052357497307172) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707914) (lf 1008918479804039244) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759956) (lf 1008923975952891990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085556937) (lf 1153040260990173192) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986683961) (lf 1153055658179723332) (lf 7986683961) (lf 7986683961))) (node (node (lf 30238650327047) (lf 9298167903037351002136) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548443) (lf 972862740790706184) (lf 1548443) (lf 1548443)) (node (lf 12691792317210438467608) (lf 1153052356020912142) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3408159)) (node (node (lf 10478164980977407000588) (lf 900814494077878302) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1630279) (lf 891803996086911014) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 130854232637496) (lf 1990885) (lf 1990885)) (lf 3449251))) (node (node (node (lf 10134560903) (lf 138551552737404) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 900818893063913524) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 127552476479496) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930401964) (lf 9002983976757023670310) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 5435940877) (lf 774706007527112728) (lf 5435940877) (lf 5435940877)) (node (lf 105015777091735) (lf 7896125296833490157620) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832836757) (lf 114358605185036) (lf 14832836757) (lf 14832836757)) (node (lf 141304224719085) (lf 1153051260267364422) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100615985488007) (lf 819749700650844188) (lf 100615985488007) (lf 100615985488007)) (node (lf 12685058205) (lf 1044920335097200652) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608356753915930) (lf 8707754996888236507156) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3359031)) (node (node (lf 855771350710796430) (lf 9297969747952281223198) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 44535120453701) (lf 140750642249755) (lf 44535120453701) (lf 44535120453701)) (node (lf 7852630117) (lf 129755660517446) (lf 7852630117) (lf 7852630117)) (lf 810731500307120152)))) (node (node (node (node (lf 1335429) (lf 819740898585133084) (lf 1335429) (lf 1335429)) (node (lf 125906229469349) (lf 11678351528) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 1071975466825269336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 134155988795496) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261243017) (lf 1135006070465912884) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071952929991475342) (lf 1135019267827138636) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8707854109071898083468) (lf 1153022668803866632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 9076770962947600744504) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 1008900884732313624) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288719541) (lf 963880284305670216) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151126) (lf 107761669537806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260675) (lf 9076897081329353392216) (lf 3260675) (lf 3260675))) (node (node (lf 48932092846089) (lf 7379517370382741323804) (lf 48932092846089) (lf 48932092846089)) (node (lf 1153027620231151800) (lf 10403102742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2072797) (lf 9076626829067826954262) (lf 2072797) (lf 2072797)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 900806791725080606) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 105565197238324) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455598217) (lf 8707502788712033533960) (lf 114912455598217) (lf 114912455598217)) (node (lf 860233) (lf 1153029267752779812) (lf 860233) (lf 860233))) (node (node (lf 5167489029) (lf 918844288233209928) (lf 5167489029) (lf 5167489029)) (node (lf 64325255864341) (lf 1135007173333450806) (lf 64325255864341) (lf 64325255864341)) (node (lf 1712209) (lf 1153030365385375752) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 8781587035567761784900) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957909) (lf 918839887301017624) (lf 12147957909) (lf 12147957909)) (node (lf 516157) (lf 9298167931624653324364) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 7674728318260832927758) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162391)) (node (node (lf 972878684850667668) (lf 9298167905236374257692) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 97926681079912863791333380) (lf 16375832692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890961617) (lf 114360350015526) (lf 123709890961617) (lf 123709890961617)) (lf 3473761))) (node (node (node (lf 7231862348606289805445) (lf 12886310947) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 1008923975550238806) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 7674521149379438624776) (lf 15772262603) (lf 15772262603)) (node (lf 8389501035) (lf 7674728331454972461094) (lf 8389501035) (lf 8389501035))) (node (node (lf 2080497675) (lf 1135030262339436640) (lf 2080497675) (lf 2080497675)) (node (lf 1499191) (lf 7527091336166825705524) (lf 1499191) (lf 1499191)) (node (lf 1761491) (lf 8781713103371979554824) (lf 1761491) (lf 1761491)) (node (lf 7047159865) (lf 8781587036667273412678) (lf 7047159865) (lf 7047159865))) (node (node (lf 87421443301523) (lf 864778000342958108) (lf 87421443301523) (lf 87421443301523)) (node (lf 1466539) (lf 1098963530357309448) (lf 1466539) (lf 1466539)) (node (lf 123709622509769) (lf 101165002326036) (lf 123709622509769) (lf 123709622509769)) (lf 3195173)) (node (node (lf 121506572181645) (lf 1135001674701570078) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736542807803314182) (lf 936849887965347896) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 108864805060676) (lf 1990887) (lf 1990887)) (lf 3375485))) (node (node (node (lf 11208351879) (lf 13087801518) (lf 11208351879) (lf 11208351879)) (node (lf 95119232770189) (lf 1135006073687605300) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 17180983304) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 1153052357631524902) (lf 16040943791) (lf 16040943791))) (node (node (lf 106505) (lf 7895918115857467949080) (lf 106505) (lf 106505)) (node (lf 100617327796375) (lf 9298122882434240004148) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443482309) (lf 130851279847436) (lf 16443482309) (lf 16443482309)) (node (lf 1153060609204125884) (lf 8707836094666878156880) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6715326495144419672198) (lf 963864888726962204) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16980091037) (lf 698139315632504846) (lf 16980091037) (lf 16980091037)) (node (lf 1728715) (lf 8707908119275567382548) (lf 1728715) (lf 1728715)) (lf 3359035)) (node (node (lf 303139) (lf 8264961087021922041886) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 972886381565771846) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 17181491270) (lf 7852564517) (lf 7852564517)) (lf 900803493190197272)))) (node (node (node (node (lf 1335431) (lf 900827138327379996) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 109962706878536) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614661) (lf 140751984877656) (lf 114912455614661) (lf 114912455614661)) (node (lf 6912794663) (lf 134156257230956) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454317793297612932) (lf 1008906378532118582) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466419) (lf 819754099905314868) (lf 1466419) (lf 1466419)) (node (lf 16040730823) (lf 8560172030501967134728) (lf 16040730823) (lf 16040730823)) (node (lf 8389566579) (lf 1153052358839484472) (lf 8389566579) (lf 8389566579))) (node (node (lf 10182836931262867980292) (lf 105564794454040) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719513) (lf 1008918479602712652) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804250415315) (lf 127552879132686) (lf 135804250415315) (lf 135804250415315)) (node (lf 3416479) (lf 9003074085033454960744) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028832560971784) (lf 9297978754052024352796) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 140750441906360) (lf 12349300792) (lf 140750441906360) (lf 140750441906360)) (node (lf 16980353181) (lf 8707800033984021921814) (lf 16980353181) (lf 16980353181)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 963857187447791646) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 900819992307105846) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668971721) (lf 1152999579059339272) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542568) (lf 9002902910864219226148) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 112711552835723) (lf 1008916274136809539) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 123158188638304) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 663629) (lf 8781587002582412951560) (lf 663629) (lf 663629)) (node (lf 16577781943) (lf 8560262135479863541828) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 7896107267041817853976) (lf 12147925125) (lf 12147925125)) (node (lf 516147) (lf 698140414741495816) (lf 516147) (lf 516147)) (node (lf 53332287348761) (lf 9076689875064563744782) (lf 53332287348761) (lf 53332287348761)) (lf 3490073)) (node (node (lf 237595) (lf 105564391850014) (lf 237595) (lf 237595)) (node (lf 112713432342661) (lf 747687708499165220) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430691536) (lf 135251071254566) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 112161730093132) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468516) (lf 100067236479030) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772246155) (lf 1153003977105915912) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 7674737338654227218470) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 774704908015468568) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 918839889180065844) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 9076870015751124008968) (lf 14430134419) (lf 14430134419)) (node (lf 1693417238545760312) (lf 8707836089169320017990) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 100615985504407) (lf 9297870667660967264284) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074909) (lf 698139315498287116) (lf 4094074909) (lf 4094074909)) (node (lf 15101272217) (lf 127553281785876) (lf 15101272217) (lf 15101272217)) (lf 3162407)) (node (node (lf 990895282651873420) (lf 1008901984646594590) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15503794375) (lf 972885282054144068) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 129755526299716) (lf 1925315) (lf 1925315)) (lf 3506557))) (node (node (node (lf 13356032135) (lf 117660831826006) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 963870387358842934) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 8707601867903835865096) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958063) (lf 7674737348549831868472) (lf 1958063) (lf 1958063))) (node (node (lf 1225023080049508360) (lf 95668787150872) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 135801968320663) (lf 963875885588070454) (lf 135801968320663) (lf 135801968320663)) (node (lf 990910679371776148) (lf 7969930265536739541004) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 17249001663) (lf 8707908152260916215888) (lf 17249001663) (lf 17249001663))) (node (node (lf 7896026205551489900678) (lf 819750800162471964) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575599) (lf 882790748645785614) (lf 12953575599) (lf 12953575599)) (node (lf 1810525) (lf 108861718052886) (lf 1810525) (lf 1810525)) (lf 3195205)) (node (node (lf 1400995) (lf 1008911880251244574) (lf 1400995) (lf 1400995)) (node (lf 48933166964745) (lf 1062958374113345606) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 130855843250256) (lf 15638241477) (lf 15638241477)) (lf 963853888912908312)))) (node (node (node (node (lf 1597579) (lf 1008913529384468508) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 138550009200764) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119311039013063) (lf 7674476113383164837896) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638257831) (lf 135255903092846) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597722763) (lf 112163071557699) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 963869287981432884) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 1153029265873731592) (lf 13624729743) (lf 13624729743)) (node (lf 16443662517) (lf 8560181070686570725444) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626131) (lf 1135002773810544664) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973658265) (lf 1135030264285593696) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164807) (lf 17181032462) (lf 135804116164807) (lf 135804116164807)) (node (lf 3383707) (lf 1153056760107286632) (lf 3383707) (lf 3383707))) (node (node (lf 119307280507017) (lf 1008911880117026844) (lf 119307280507017) (lf 119307280507017)) (node (lf 680003) (lf 13288562758) (lf 680003) (lf 680003)) (node (lf 1843297) (lf 91270471270436) (lf 1843297) (lf 1843297)) (lf 3391835))) (node (node (node (lf 11074084997) (lf 13087637672) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 117660630450262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262142083443769540) (lf 7305577260705321746440) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108407095464) (lf 9076770951952484466724) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 112711552966797) (lf 963882476215304259) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025301) (lf 1135017068938100808) (lf 134702591025301) (lf 134702591025301)) (node (lf 794705) (lf 8560262102494514708488) (lf 794705) (lf 794705)) (node (lf 7986913369) (lf 8707908145663846449220) (lf 7986913369) (lf 7986913369))) (node (node (lf 47830836387863) (lf 8265060162915189489688) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558540946620442) (lf 828747552714588168) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510288969) (lf 9076770939857856561166) (lf 6510288969) (lf 6510288969)) (lf 3473693)) (node (node (lf 1269907) (lf 95669055635486) (lf 1269907) (lf 1269907)) (node (lf 15369609413) (lf 1044925283906158628) (lf 15369609413) (lf 15369609413)) (node (lf 140752589619408) (lf 114361557975096) (lf 140752589619408) (lf 140752589619408)) (lf 3482023))) (node (node (node (lf 2617434119) (lf 123156846370912) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 123156980662368) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 107761266884616) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 7969930279830390702118) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11745353871) (lf 7526974227183351070744) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 7527172400960118521908) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443400389) (lf 1152999579327774732) (lf 16443400389) (lf 16443400389)) (node (lf 14020088513050675347516) (lf 8707908146763358076998) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782161559) (lf 1008898685977493532) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559213) (lf 882790748511567884) (lf 12953559213) (lf 12953559213)) (node (lf 778333) (lf 7969732111551181389844) (lf 778333) (lf 778333)) (lf 3375413)) (node (node (lf 10551960965571011592206) (lf 7379508364282998194206) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14430036103) (lf 1062957274601717828) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 17181474884) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 878287699444989976))) (node (node (node (lf 4899151881) (lf 138551552753788) (lf 4899151881) (lf 4899151881)) (node (lf 8707709974640019669132) (lf 112163072344140) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 7231871349203642138632) (lf 130306960629957) (lf 130306960629957)) (node (lf 909417) (lf 8560226100085774745656) (lf 909417) (lf 909417))) (node (node (lf 12013707411) (lf 1134999475275661336) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 8265042165009354391606) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269854576788) (lf 1153052355886694412) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17181819070) (lf 9003083079038570184784) (lf 17181819070) (lf 17181819070))) (node (node (lf 31337759301653) (lf 963865988238589980) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292319) (lf 1044920335231418382) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 129752439291926) (lf 8389369933) (lf 8389369933)) (lf 3162439)) (node (node (lf 1315106070263537698) (lf 8265042151815214858270) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 44535120437257) (lf 1107994368239648838) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 127557845188696) (lf 15906676901) (lf 15906676901)) (lf 1134990677303123992))))) (node (node (node (node (node (lf 1106053) (lf 107213927710748) (lf 1106053) (lf 1106053)) (node (lf 95119098552453) (lf 8265105202209998159902) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852041) (lf 140751448268880) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449944167) (lf 17181638744) (lf 7449944167) (lf 7449944167))) (node (node (lf 92919001325701) (lf 1008905283517022260) (lf 92919001325701) (lf 92919001325701)) (node (lf 131403384938639) (lf 1008916279237279816) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 9002758780282980319240) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577896691) (lf 8707836081472738623544) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 900814493675225112) (lf 1220629) (lf 1220629)) (node (lf 3825655861) (lf 9298122883533751631926) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 1153003977508569102) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224555201) (lf 1153049062452035672) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31337759285257) (lf 8264952078723155656732) (lf 31337759285257) (lf 31337759285257)) (node (lf 141300197744825) (lf 891797948303196180) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980386013) (lf 7674674279463350894614) (lf 16980386013) (lf 16980386013)) (lf 3424585))) (node (node (node (lf 1409359877) (lf 819741998096760862) (lf 1409359877) (lf 1409359877)) (node (lf 1324114368157466630) (lf 117659422490710) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595147913) (lf 6051171642093026263048) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 7969822192339821985828) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 123158390112352) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 918834391219273782) (lf 1482805) (lf 1482805)) (node (lf 130855844003982) (lf 8781541966586139164680) (lf 130855844003982) (lf 130855844003982)) (node (lf 1135041812513980596) (lf 7969930296323065118788) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537345173) (lf 8264961083723387158552) (lf 10537345173) (lf 10537345173)) (node (lf 833265998702641304) (lf 9298167929425630068808) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 972895731106496662) (lf 1153012773601722382) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3457297) (lf 1153056760912593012) (lf 3457297) (lf 3457297))) (node (node (lf 119309428007049) (lf 9298077833243826683932) (lf 119309428007049) (lf 119309428007049)) (node (lf 1613893) (lf 15570264168) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 135250937036836) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 138549740724348) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 1135017068535447624) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262142083443753096) (lf 82472499068936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 7674674288259443916838) (lf 16040943787) (lf 16040943787))) (node (node (lf 7527046286980775231620) (lf 1135019264605519939) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9002839869819446395028) (lf 1135024765519495254) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123159329734856) (lf 8707908112678497615880) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852597337) (lf 7969930297422576746566) (lf 7852597337) (lf 7852597337))) (node (node (lf 47830836371463) (lf 756691609286066204) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564851) (lf 1044920334828765192) (lf 1564851) (lf 1564851)) (node (lf 15101272279) (lf 1153056754067488782) (lf 15101272279) (lf 15101272279)) (lf 3440927)) (node (node (lf 10478164998020038606868) (lf 918828892587393054) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 56630687899719) (lf 936839992360697894) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876163) (lf 134152767569976) (lf 1876163) (lf 1876163)) (lf 3506553))) (node (node (node (lf 11208302727) (lf 107214598946870) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 918833291573428276) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 129751499767816) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 9076770953051996094502) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 122889) (lf 783713206781853720) (lf 122889) (lf 122889)) (node (lf 101717107859607) (lf 8265060178308352278580) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443449541) (lf 118756651761676) (lf 16443449541) (lf 16443449541)) (node (lf 141304224653501) (lf 1153052359779008582) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 118208171532423) (lf 105564660269084) (lf 118208171532423) (lf 118208171532423)) (node (lf 16980091061) (lf 1062934733606715404) (lf 16980091061) (lf 16980091061)) (node (lf 1810643) (lf 8560226080294565445652) (lf 1810643) (lf 1810643)) (lf 3408183)) (node (node (lf 87421510402190) (lf 864791194616905758) (lf 87421510402190) (lf 87421510402190)) (node (lf 48933166964805) (lf 140750642700356) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 130855172161606) (lf 7315693637) (lf 7315693637)) (lf 819738699561877528)))) (node (node (node (node (lf 1597573) (lf 105563585798172) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 98967590600756) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135164195684672269221896) (lf 1098997064589541464) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 135255500439656) (lf 7449927719) (lf 7449927719))) (node (node (lf 756688309476966532) (lf 105565330628662) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071961176664260750) (lf 1008923975818674262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027415751) (lf 7305793433487435923464) (lf 14027415751) (lf 14027415751)) (node (lf 16577880243) (lf 9003056044246666379320) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 1135001674298916888) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107974313) (lf 1008916280579457096) (lf 101717107974313) (lf 101717107974313)) (node (lf 103367511432038939215052822) (lf 108861181181966) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293443) (lf 1153055659521900632) (lf 3293443) (lf 3293443))) (node (node (lf 10330428896601853558792) (lf 7527091322972686172188) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231151800) (lf 140747891458070) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1810589) (lf 7674728322658879438870) (lf 1810589) (lf 1810589)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 900827138461597726) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 900818892795478068) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906181) (lf 8781289765007005958152) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 7969885242734605287460) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5167620109) (lf 963880277192015939) (lf 5167620109) (lf 5167620109)) (node (lf 64324987297813) (lf 109964049104968) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 7969930263337716285448) (lf 5436448841) (lf 5436448841)) (node (lf 16577880279) (lf 9002947964452679057476) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 963875883574804504) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 9298167937122211463254) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 1153029266276384782) (lf 1777753) (lf 1777753)) (lf 3375385)) (node (node (lf 7969822186296669536392) (lf 94569275572254) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11953940559313576148996) (lf 16375570548) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 141302345474265) (lf 118758396592166) (lf 141302345474265) (lf 141302345474265)) (lf 3490145))) (node (node (node (lf 1006706695) (lf 12886310979) (lf 1006706695) (lf 1006706695)) (node (lf 128104447385737) (lf 1135024765116842070) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 7969669054559328321544) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 8707745999584586399782) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080497671) (lf 1135030259721961539) (lf 2080497671) (lf 2080497671)) (node (lf 31339772698647) (lf 7896026217641687826484) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990867) (lf 9003074032256896827400) (lf 1990867) (lf 1990867)) (node (lf 1693418338862825560) (lf 9002947965552190685254) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 100615582834835) (lf 7526983236581629083676) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466523) (lf 1107970729612066824) (lf 1466523) (lf 1466523)) (node (lf 123709622509721) (lf 107762072190996) (lf 123709622509721) (lf 123709622509721)) (lf 3260709)) (node (node (lf 846763051944411276) (lf 810743601041932318) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217821732469624815622) (lf 891820488761327684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 114362363281476) (lf 1892547) (lf 1892547)) (lf 3391869))) (node (node (node (lf 13355835527) (lf 109964250431560) (lf 13355835527) (lf 13355835527)) (node (lf 130303739125925) (lf 105565331488822) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 6125057697579801018376) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 7674728341350577111096) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435924489) (lf 8264852997332330070040) (lf 5435924489) (lf 5435924489)) (node (lf 135801968418983) (lf 9298167918430513791028) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832672917) (lf 135249326424076) (lf 14832672917) (lf 14832672917)) (node (lf 1153060608667254972) (lf 8781623070961850581072) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 7895918115861830975622) (lf 1008900885000749084) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564735) (lf 10403037198) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1153049057888632852) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 319523) (lf 900825489194156062) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 972886379418288198) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 118761215164496) (lf 6778560549) (lf 6778560549)) (lf 900827138058944536)))) (node (node (node (node (lf 1597575) (lf 918841536836894748) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 112161730134092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119310502125765) (lf 1062977065811017832) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040927463) (lf 135255768875116) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294652502150) (lf 1135007169977540662) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3691421747) (lf 105565197287476) (lf 3691421747) (lf 3691421747)) (node (lf 14027382927) (lf 8707745983091911983112) (lf 14027382927) (lf 14027382927)) (node (lf 8389566517) (lf 9076897063737167347768) (lf 8389566517) (lf 8389566517))) (node (node (lf 86321931657363) (lf 918829991696367640) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107875993) (lf 1135019269169315916) (lf 101717107875993) (lf 101717107875993)) (node (lf 135804250415303) (lf 129751902421006) (lf 135804250415303) (lf 135804250415303)) (node (lf 3449251) (lf 1153051262549065832) (lf 3449251) (lf 3449251))) (node (node (lf 84122774184073) (lf 900825489059938332) (lf 84122774184073) (lf 84122774184073)) (node (lf 565315) (lf 13154607172) (lf 565315) (lf 565315)) (node (lf 6510338135) (lf 9002947939163911618582) (lf 6510338135) (lf 6510338135)) (lf 3539287))) (node (node (node (lf 4630814725) (lf 1008893184392585246) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 963870387090407478) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 119311039013001) (lf 81372987424776) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 1153030367264423972) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049477) (lf 1008916280780783688) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 138551351427196) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 9002947931467330224136) (lf 6510223433) (lf 6510223433)) (node (lf 16577650871) (lf 8707836088069808390212) (lf 16577650871) (lf 16577650871))) (node (node (lf 6641530511650192507012) (lf 8265042148516679974936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516123) (lf 10402988040) (lf 516123) (lf 516123)) (node (lf 5973401673) (lf 1153030365788028942) (lf 5973401673) (lf 5973401673)) (lf 3375389)) (node (node (lf 253979) (lf 963862689837924382) (lf 253979) (lf 253979)) (node (lf 15369576645) (lf 882795697320525860) (lf 15369576645) (lf 15369576645)) (node (lf 123709823844560) (lf 17181229094) (lf 123709823844560) (lf 123709823844560)) (lf 3342691))) (node (node (node (lf 1543626759) (lf 112161729380419) (lf 1543626759) (lf 1543626759)) (node (lf 1044928033423917192) (lf 12886327468) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 90169080578056) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 7969885243834116915238) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96217938911367) (lf 783712107270209560) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 963875885453852724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564352197) (lf 1153052355618258952) (lf 14564352197) (lf 14564352197)) (node (lf 1024123) (lf 8781623065464292442182) (lf 1024123) (lf 1024123))) (node (node (lf 118208171548823) (lf 95668787183644) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 10403020812) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 129752305074196) (lf 14564270233) (lf 14564270233)) (lf 3211559)) (node (node (lf 8117414155484147122316) (lf 1135002774213197854) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13490512007) (lf 972885279906660420) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 130855037943876) (lf 1925283) (lf 1925283)) (lf 3539325))) (node (node (node (lf 1122313) (lf 123156980039715) (lf 1122313) (lf 1122313)) (node (lf 1062952877763674276) (lf 1008906383632629814) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960662733) (lf 8781388844198808289288) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449976937) (lf 7969885253729721565240) (lf 7449976937) (lf 7449976937))) (node (node (lf 1204243) (lf 105564391800856) (lf 1204243) (lf 1204243)) (node (lf 7010591510958326464662) (lf 1008911881861857334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269854691476) (lf 8707800028486463782924) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 17181884654) (lf 8781695128555888640080) (lf 17181884654) (lf 17181884654))) (node (node (lf 7896026205551422750854) (lf 105564794486812) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 891797947900542990) (lf 12953575583) (lf 12953575583)) (node (lf 6510321741) (lf 114359276273686) (lf 6510321741) (lf 6510321741)) (lf 3260741)) (node (node (lf 1466531) (lf 1135012669817847838) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 1071965573368102982) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 134154378182736) (lf 15638241445) (lf 15638241445)) (lf 963877532842246168)))) (node (node (node (node (lf 1597587) (lf 1134992876326379548) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 98967724818484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 1152998479547695112) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577847527) (lf 17181818990) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624254603) (lf 112163273834572) (lf 13624254603) (lf 13624254603)) (node (lf 12282388627) (lf 1008905284255219764) (lf 12282388627) (lf 12282388627)) (node (lf 16040681615) (lf 7674737322161552801800) (lf 16040681615) (lf 16040681615)) (node (lf 16980549861) (lf 8707755023276515573828) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312403) (lf 864790094702608408) (lf 10537312403) (lf 10537312403)) (node (lf 106115288604825) (lf 8265060189303468556360) (lf 106115288604825) (lf 106115288604825)) (node (lf 118211661586583) (lf 7305649321597894688782) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 1153052362329145452) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007063) (lf 1135012669683630108) (lf 119309428007063) (lf 119309428007063)) (node (lf 1614019) (lf 13959913552) (lf 1614019) (lf 1614019)) (node (lf 53332555800657) (lf 114360215797796) (lf 53332555800657) (lf 53332555800657)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 13087801512) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 123158188589152) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 7674512142180183867400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 8707908128071660404772) (lf 1925227) (lf 1925227))) (node (node (lf 774704907278172292) (lf 963882483530252364) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 963882482120966220) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027432137) (lf 8707836055084459556872) (lf 14027432137) (lf 14027432137)) (node (lf 7986913337) (lf 1153049061109858372) (lf 7986913337) (lf 7986913337))) (node (node (lf 47832447000599) (lf 9298077831044803428376) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 882790748243132424) (lf 1564861) (lf 1564861)) (node (lf 53332287234073) (lf 1153040261392826382) (lf 53332287234073) (lf 53332287234073)) (lf 3490077)) (node (node (lf 1269899) (lf 810742501530304542) (lf 1269899) (lf 1269899)) (node (lf 13758931077) (lf 1062939682415673380) (lf 13758931077) (lf 13758931077)) (node (lf 106994141370981130044981282) (lf 118759604551736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3252619))) (node (node (node (lf 4764917767) (lf 123156845822019) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 138550143451260) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 108860778528776) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598604) (lf 8707800042780114944038) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 783713206178758790) (lf 7895909108658213191704) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101717107957927) (lf 7896107282434980642868) (lf 101717107957927) (lf 101717107957927)) (node (lf 14161584277) (lf 81373255860236) (lf 14161584277) (lf 14161584277)) (node (lf 14020088513050675216444) (lf 9076843028238220197958) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100615985488019) (lf 1134999475544096796) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 891797947766325260) (lf 12953559197) (lf 12953559197)) (node (lf 761939) (lf 7674674278363839266836) (lf 761939) (lf 761939)) (lf 3391797)) (node (node (lf 10551960982613777399830) (lf 7527082316872943042590) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503777927) (lf 1071964473856475204) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 114362497499206) (lf 1876069) (lf 1876069)) (lf 711652308504789016))) (node (node (node (lf 9740205143286557491204) (lf 105565196410932) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763625100) (lf 117660630483030) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 7305658325498614562824) (lf 121509793800333) (lf 121509793800333)) (node (lf 909393) (lf 8707800052675719594040) (lf 909393) (lf 909393))) (node (node (lf 14161191059) (lf 95669055586328) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 9298059833138968330294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1761367) (lf 81373390077966) (lf 1761367) (lf 1761367)) (node (lf 16510730430) (lf 9076897076931306881104) (lf 16510730430) (lf 16510730430))) (node (node (lf 48929945346069) (lf 1008901984512376860) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564855) (lf 1062934733740933134) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 135249997512726) (lf 6241755165) (lf 6241755165)) (lf 3211591)) (node (node (lf 1315106069256880132) (lf 9298059819944828796958) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57730333745221) (lf 140750776918086) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 129756868477016) (lf 16443547845) (lf 16443547845)) (lf 1135014318682636312))))) (node (node (node (node (node (lf 1138821) (lf 107214061928476) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 9298122870339612098590) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874249) (lf 1044953871208480856) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 129757942218856) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 1008905279020490804) (lf 110511187370117) (lf 110511187370117)) (node (lf 855780147877691534) (lf 1135017068803883080) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898132620) (lf 1153012773199069192) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 8781623057767711047736) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 918828892184739864) (lf 15944596496403) (lf 15944596496403)) (node (lf 3825655833) (lf 9298167919530025418806) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151174) (lf 90169483231246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304157438144) (lf 9076870059731589120088) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48929945329673) (lf 9297969746852769595420) (lf 48929945329673) (lf 48929945329673)) (node (lf 141300197728441) (lf 936833944576983060) (lf 141300197728441) (lf 141300197728441)) (node (lf 15101304989) (lf 7969822184643240591382) (lf 15101304989) (lf 15101304989)) (lf 3457353))) (node (node (node (lf 2483101701) (lf 105563720015902) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 123156980629600) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013061) (lf 7305550239107557474312) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 1153022670682914852) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946263563) (lf 138551351017539) (lf 1946263563) (lf 1946263563)) (node (lf 31339638464533) (lf 963870387493060662) (lf 31339638464533) (lf 31339638464533)) (node (lf 130855843971214) (lf 9002902895471056437256) (lf 130855843971214) (lf 130855843971214)) (node (lf 2023543) (lf 8560226106682844512324) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 9297978751853001097240) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845495894168) (lf 8265105227498765598796) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1108004270019068054) (lf 7969822180245194080270) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3178773)) (node (node (lf 828746454143238280) (lf 8265105201110486532124) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 42336097181701) (lf 15838961772) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457315920) (lf 17181212708) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 11678351523) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 1008918477992099916) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 6124994647185017716744) (lf 1663051) (lf 1663051)) (node (lf 1071986469458493610) (lf 7969822193439333613606) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918828892453707908) (lf 1008923970718318659) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857884217955877012) (lf 1135030263077634144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 9076842994153359736840) (lf 1728595) (lf 1728595)) (node (lf 7852597305) (lf 8560226107782356140102) (lf 7852597305) (lf 7852597305))) (node (node (lf 47832447049751) (lf 774706007795548188) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564843) (lf 1062934733338279944) (lf 1564843) (lf 1564843)) (node (lf 14564384969) (lf 82473304375316) (lf 14564384969) (lf 14564384969)) (lf 3522847)) (node (node (lf 10478164998020038606860) (lf 963864888861179934) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12027736550504451858498) (lf 1044926383417786406) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876131) (lf 135252279214136) (lf 1876131) (lf 1876131)) (lf 3187075))) (node (node (node (lf 13355786375) (lf 12886327459) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 963869287847215156) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 130851011411976) (lf 130306155323595) (lf 130306155323595)) (node (lf 201218077835366) (lf 8707908129171172032550) (lf 201218077835366) (lf 201218077835366))) (node (node (lf 5435940873) (lf 864778000074522648) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669479) (lf 9298077846437966217268) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564237461) (lf 127552744914956) (lf 14564237461) (lf 14564237461)) (node (lf 1153060609204256988) (lf 1153056757825585222) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 118209782210711) (lf 900814493943660572) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992669) (lf 1071941932861472780) (lf 12684992669) (lf 12684992669)) (node (lf 1810635) (lf 8707800032884510294036) (lf 1810635) (lf 1810635)) (lf 3424567)) (node (node (lf 104464276209814) (lf 7379517371482252951582) (lf 104464276209814) (lf 104464276209814)) (node (lf 57729259987013) (lf 936857584546742342) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 134153707094086) (lf 7315693605) (lf 7315693605)) (lf 105563317362712)))) (node (node (node (node (lf 1138823) (lf 107215269888028) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 100067102228534) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135754527527676485877768) (lf 1108004263844298840) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986798663) (lf 17181769832) (lf 7986798663) (lf 7986798663))) (node (node (lf 900803497552822404) (lf 107215270101046) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176664227982) (lf 1135024765385277526) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16040730827) (lf 7674728314962298044424) (lf 16040730827) (lf 16040730827)) (node (lf 1108019665060905138) (lf 9076843020541638803512) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 29139004465157) (lf 810743600639279128) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107974297) (lf 1135017070146060360) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038389123694614) (lf 114358739402766) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326211) (lf 1153056759033544792) (lf 3326211) (lf 3326211))) (node (node (lf 10330573028832560988180) (lf 7896026204447548293148) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 140750441922748) (lf 140747555692566) (lf 140750441922748) (lf 140750441922748)) (node (lf 16980353229) (lf 7674737329858134196246) (lf 16980353229) (lf 16980353229)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 918821190502998046) (lf 4630618117) (lf 4630618117)) (node (lf 100616656707719) (lf 1008905283852566580) (lf 100616656707719) (lf 100616656707719)) (node (lf 119310502109321) (lf 9002650693891923230728) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 8707755005684329529380) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049483) (lf 963880284506996808) (lf 95118293049483) (lf 95118293049483)) (node (lf 93089501971846011145191444) (lf 112163072360524) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510223437) (lf 8560226073697495678984) (lf 6510223437) (lf 6510223437)) (node (lf 16577880247) (lf 9076734940747651481668) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 1008911879848591384) (lf 10537312389) (lf 10537312389)) (node (lf 499739) (lf 698134917183275016) (lf 499739) (lf 499739)) (node (lf 53332287348809) (lf 7674737325460087685134) (lf 53332287348809) (lf 53332287348809)) (lf 3408153)) (node (node (lf 972878684850667656) (lf 95668787200030) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11953940561512599404548) (lf 16510050422) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345474257) (lf 129753513033766) (lf 141302345474257) (lf 141302345474257)) (lf 3514795))) (node (node (node (lf 1543577607) (lf 13087801516) (lf 1543577607) (lf 1543577607)) (node (lf 128105521160329) (lf 1135030262674980960) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925323) (lf 8707538817509052563464) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 8781532975879558823974) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 1135030264486920288) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508519) (lf 8264961099116549947444) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728659) (lf 1153051256106614792) (lf 1728659) (lf 1728659)) (node (lf 1693418338862694456) (lf 9076734941847163109446) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 118207768879251) (lf 7895918118056491204636) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 140747891343368) (lf 1400987) (lf 1400987)) (node (lf 119311441666201) (lf 114359142055956) (lf 119311441666201) (lf 119311441666201)) (lf 3309861)) (node (node (lf 990878240020267148) (lf 105564794503198) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736550504384708614) (lf 891820486613844036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 118760409858116) (lf 1892515) (lf 1892515)) (lf 3416479))) (node (node (node (lf 11208417415) (lf 112161863598147) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884133) (lf 900819992575541302) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301381) (lf 7305649318299359805448) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958119) (lf 7969876246530466807864) (lf 1958119) (lf 1958119))) (node (node (lf 663565) (lf 9297870665461944008728) (lf 663565) (lf 663565)) (node (lf 135801968418967) (lf 900825490804768822) (lf 135801968418967) (lf 135801968418967)) (node (lf 16443285653) (lf 17181016076) (lf 16443285653) (lf 16443285653)) (node (lf 1139544861982818492) (lf 9076770976141740277840) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 7896026205551489900690) (lf 1135001674567352348) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 738675560569667598) (lf 4228309023) (lf 4228309023)) (node (lf 1663131) (lf 101165136543766) (lf 1663131) (lf 1663131)) (lf 3547567)) (node (node (lf 1351843) (lf 918839887703670814) (lf 1351843) (lf 1351843)) (node (lf 44535120453641) (lf 1044943975603830854) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 127557308317776) (lf 15906709733) (lf 15906709733)) (lf 918817891968114712)))) (node (node (node (node (lf 1204363) (lf 963856087936163868) (lf 1204363) (lf 1204363)) (node (lf 8412526040113757855906) (lf 117659288272982) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128106595147973) (lf 140753058881640) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 17181802604) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812294652502148) (lf 109964048269379) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12282405043) (lf 900818893198131252) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 8781532959386884407304) (lf 16040730767) (lf 16040730767)) (node (lf 16980549875) (lf 7674737355146901635140) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516071190675) (lf 963865987970154520) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288703145) (lf 1008923977160851542) (lf 106115288703145) (lf 106115288703145)) (node (lf 119311441649815) (lf 130851414065166) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 9076897090125446414440) (lf 3514795) (lf 3514795))) (node (node (lf 101715094462613) (lf 918839887569453084) (lf 101715094462613) (lf 101715094462613)) (node (lf 581699) (lf 13154345028) (lf 581699) (lf 581699)) (node (lf 6510338079) (lf 1153040261929697302) (lf 6510338079) (lf 6510338079)) (lf 3211609))) (node (node (node (lf 9463472261) (lf 1134993975838007326) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 1008906383364194358) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 6051198663690790535176) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 8707836070477622345764) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093893) (lf 1135017065582231619) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 918844286823923784) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223433) (lf 9076734907762302648328) (lf 6510223433) (lf 6510223433)) (node (lf 1112522164304265398) (lf 8781623064364780814404) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 9298059816646293913624) (lf 1237015) (lf 1237015)) (node (lf 1007679) (lf 738675560167014408) (lf 1007679) (lf 1007679)) (node (lf 48934106505241) (lf 7969930266636251168782) (lf 48934106505241) (lf 48934106505241)) (lf 3391773)) (node (node (lf 1286299) (lf 1008898686111711262) (lf 1286299) (lf 1286299)) (node (lf 13490495621) (lf 891802896575283236) (lf 13490495621) (lf 13490495621)) (node (lf 140752589652184) (lf 107764488110136) (lf 140752589652184) (lf 140752589652184)) (lf 3244399))) (node (node (node (lf 2617368583) (lf 112163273670732) (lf 2617368583) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 112161864384588) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 91268592222216) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590573) (lf 8707755006783841157158) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480967) (lf 6641530511643681980440) (lf 10671480967) (lf 10671480967)) (node (lf 93696104730989123407855638) (lf 1008911881727639604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449555) (lf 1153055654153191432) (lf 16443449555) (lf 16443449555)) (node (lf 2072701) (lf 9076770970644182138950) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834823) (lf 900812294920405020) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107741) (lf 738675560435449868) (lf 8389107741) (lf 8389107741)) (node (lf 123709622395033) (lf 135249863294996) (lf 123709622395033) (lf 123709622395033)) (lf 3309863)) (node (node (lf 1302559) (lf 6715425577628246376478) (lf 1302559) (lf 1302559)) (node (lf 118210990497927) (lf 1044942876092203076) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 134153572876356) (lf 1990851) (lf 1990851)) (lf 3383707))) (node (node (node (lf 1677795335) (lf 123156980039747) (lf 1677795335) (lf 1677795335)) (node (lf 1062944631225090188) (lf 1135007173199233078) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301325) (lf 9002749773083725561864) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 9076689898154307928120) (lf 909421) (lf 909421))) (node (node (lf 1543675923) (lf 918826693161484312) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925158) (lf 7527172402059630149686) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098997070428668052) (lf 1153035863212032012) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140753999085758) (lf 8781713142954398154832) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1253401) (lf 900815593455288348) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 936833944174329870) (lf 1581247) (lf 1581247)) (node (lf 8389402717) (lf 118757322850326) (lf 8389402717) (lf 8389402717)) (lf 3293509)) (node (node (lf 1351717) (lf 7527172388865490616350) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1071965571220619334) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 135253889826896) (lf 16443613413) (lf 16443613413)) (lf 1008889885857701912)))) (node (node (node (node (lf 7158066364012550996100) (lf 92369580482590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 100067236446262) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 5460875831733246869512) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 135256305746036) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 117660629778499) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 1135006073821823028) (lf 16308953267) (lf 16308953267)) (node (lf 16040648847) (lf 7969885227341442498568) (lf 16040648847) (lf 16040648847)) (node (lf 139104664461493) (lf 8781541999571487998020) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12147925139) (lf 7379508360984463310872) (lf 12147925139) (lf 12147925139)) (node (lf 7084382990303170461848) (lf 9298077857433082495048) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 135804116164759) (lf 1153011674090078222) (lf 135804116164759) (lf 135804116164759)) (node (lf 3211529) (lf 1153055660864077932) (lf 3211529) (lf 3211529))) (node (node (lf 101715094446217) (lf 8265042150715703230492) (lf 101715094446217) (lf 101715094446217)) (node (lf 1630403) (lf 14496784472) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 118758262374436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 109962437656611) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 138551351378044) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 8707529810309797806088) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1153049058962374692) (lf 16040960235) (lf 16040960235))) (node (node (lf 918820095354028164) (lf 1008918477656555596) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 6936804533563976614036) (lf 1008918478394753100) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101206733) (lf 8781623031379431981064) (lf 15101206733) (lf 15101206733)) (node (lf 7986815065) (lf 1153051260133146692) (lf 7986815065) (lf 7986815065))) (node (node (lf 30238650327059) (lf 8265105198911463276568) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 891797947497889800) (lf 1548467) (lf 1548467)) (node (lf 6510288921) (lf 8707908115977032499214) (lf 6510288921) (lf 6510288921)) (lf 3522845)) (node (node (lf 1286173) (lf 819749700785061918) (lf 1286173) (lf 1286173)) (node (lf 15369543813) (lf 1098968479434702884) (lf 15369543813) (lf 15369543813)) (node (lf 1892581) (lf 127555697705016) (lf 1892581) (lf 1892581)) (lf 3408249))) (node (node (node (lf 4765048839) (lf 123158389948512) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 819754099771097140) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 114358336749576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930598572) (lf 9002947947960004640806) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1006739465) (lf 8264843990133075312664) (lf 1006739465) (lf 1006739465)) (node (lf 101717107957911) (lf 8265042163909842763828) (lf 101717107957911) (lf 101717107957911)) (node (lf 16443400341) (lf 107761535320076) (lf 16443400341) (lf 16443400341)) (node (lf 14020088513050138345532) (lf 1153049061244076102) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118208171532435) (lf 95669055619100) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980123837) (lf 936833944040112140) (lf 16980123837) (lf 16980123837)) (node (lf 1007709) (lf 7674728321559367811092) (lf 1007709) (lf 1007709)) (lf 3424565)) (node (node (lf 10551960982613777399822) (lf 7896017198347805163550) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486466154191170060422) (lf 1098986069473263684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 118760544075846) (lf 7047258181) (lf 7047258181)) (lf 94568201084952))) (node (node (node (lf 92919001325703) (lf 107215270084660) (lf 92919001325703) (lf 92919001325703)) (node (lf 96218744414351) (lf 123158188621920) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 7674593206973476683784) (lf 130305886822541) (lf 130305886822541)) (node (lf 893033) (lf 9002947957855609290808) (lf 893033) (lf 893033))) (node (node (lf 12013723795) (lf 810742501127651352) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254343) (lf 82472901722126) (lf 65426915254343) (lf 65426915254343)) (node (lf 17249050849) (lf 8707908156658962727000) (lf 17249050849) (lf 17249050849))) (node (node (lf 31337759301641) (lf 1135002774078980124) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819226783) (lf 1071941932995690510) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 17181098006) (lf 8389369885) (lf 8389369885)) (lf 3227975)) (node (node (lf 10773348927598900822020) (lf 7896125284738862252062) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166948361) (lf 972891876976427088) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 130856380121176) (lf 16443547813) (lf 16443547813)) (lf 711654507528044572))))) (node (node (node (node (node (lf 1204357) (lf 810733699330375708) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 9298167906335885885470) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745161) (lf 1044953869060997208) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 130857453863016) (lf 7047274535) (lf 7047274535))) (node (node (lf 110512261111941) (lf 1008913530995081268) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664260774) (lf 1008918478260535372) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854107422429315212) (lf 7674674271766769500168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 9002983986652628320312) (lf 16443662515) (lf 16443662515))) (node (node (lf 29138736029715) (lf 963864888458526744) (lf 29138736029715) (lf 29138736029715)) (node (lf 3825639449) (lf 918844288031883336) (lf 3825639449) (lf 3825639449)) (node (lf 103366625961301253300994070) (lf 101164599672846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3187075) (lf 1153052360986968152) (lf 3187075) (lf 3187075))) (node (node (lf 48932092846101) (lf 864791194482688028) (lf 48932092846101) (lf 48932092846101)) (node (lf 106115624304824) (lf 1044920335634071572) (lf 106115624304824) (lf 106115624304824)) (node (lf 1810637) (lf 8560117995003019984918) (lf 1810637) (lf 1810637)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 107215269904414) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 138550143418492) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035269) (lf 7969633025762309292040) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 8781532974780047196196) (lf 1908841) (lf 1908841))) (node (node (lf 5167489035) (lf 138551552901244) (lf 5167489035) (lf 5167489035)) (node (lf 64325255864357) (lf 1008906383766847542) (lf 64325255864357) (lf 64325255864357)) (node (lf 130855441318030) (lf 9076689871766028861448) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986798647) (lf 8707800059272789360708) (lf 7986798647) (lf 7986798647))) (node (node (lf 10268876933) (lf 900825488791502872) (lf 10268876933) (lf 10268876933)) (node (lf 864792845361676440) (lf 9298122895628379537484) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1108004270018969750) (lf 1153022669206519822) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3277077)) (node (node (lf 972861642219094152) (lf 9298122869240100470812) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11953832472922519257092) (lf 15973179502) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1585320401323098192) (lf 107763280150566) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440993))) (node (node (node (lf 13221798021) (lf 13087654060) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 1135019267558703180) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679563) (lf 7305586267904576503816) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 1153022670817132582) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 1135024762163740739) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 864791196093300788) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839151123) (lf 1153049057083326472) (lf 5839151123) (lf 5839151123)) (node (lf 7852466233) (lf 8707800060372300988486) (lf 7852466233) (lf 7852466233))) (node (node (lf 84023517546404981246148614) (lf 6641539521041959993372) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1564827) (lf 1071941932593037320) (lf 1564827) (lf 1564827)) (node (lf 14564384921) (lf 1153003977911222292) (lf 14564384921) (lf 14564384921)) (lf 3178789)) (node (node (lf 85837127663780156267462668) (lf 1008900885134966814) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027664485213765386246) (lf 1062940781927301158) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925351) (lf 17181376568) (lf 1925351) (lf 1925351)) (lf 3219847))) (node (node (node (lf 10134610055) (lf 12886327363) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 1008905284121002036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 135249057988616) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958123) (lf 1153051258119880742) (lf 1958123) (lf 1958123))) (node (node (lf 663567) (lf 7379409281792660979736) (lf 663567) (lf 663567)) (node (lf 135802102669463) (lf 8265105214304626065460) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443449493) (lf 129751768203276) (lf 16443449493) (lf 16443449493)) (node (lf 1153060609204256956) (lf 8560262142076933308496) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 118209782145159) (lf 918828892453175324) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091053) (lf 1098963530625744908) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 1153040261795479572) (lf 1810587) (lf 1810587)) (lf 3522871)) (node (node (lf 104464276209806) (lf 7527091324072197799966) (lf 104464276209806) (lf 104464276209806)) (node (lf 40136939708425) (lf 936857582399258694) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 135253218738246) (lf 7852564549) (lf 7852564549)) (lf 107215269855256)))) (node (node (node (node (lf 1204359) (lf 900805692213452828) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 12886311080) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485861384) (lf 140751985139800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798631) (lf 130857722298476) (lf 7986798631) (lf 7986798631))) (node (node (lf 900812293645844612) (lf 918834384642531382) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 1135030262943416416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027415695) (lf 7969876220142187741192) (lf 14027415695) (lf 14027415695)) (node (lf 2007157) (lf 1153051259327840312) (lf 2007157) (lf 2007157))) (node (node (lf 10182836929063844724740) (lf 819750799894036504) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719529) (lf 963882483328925772) (lf 106115288719529) (lf 106115288719529)) (node (lf 119311441748167) (lf 118756785979406) (lf 119311441748167) (lf 119311441748167)) (node (lf 3350935) (lf 8781713156148537688168) (lf 3350935) (lf 3350935))) (node (node (lf 10330573028832560988168) (lf 8264961085922410414108) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 140750441922744) (lf 11007123492) (lf 140750441922744) (lf 140750441922744)) (node (lf 14832738461) (lf 1153030366324899862) (lf 14832738461) (lf 14832738461)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 918841536971112478) (lf 2483200005) (lf 2483200005)) (node (lf 100617059360903) (lf 105565331456054) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 9076437670186895654920) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 8781541981979301953572) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112710479093899) (lf 1008916274136809507) (lf 112710479093899) (lf 112710479093899)) (node (lf 93091568025198314593337380) (lf 117660630499414) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223437) (lf 8707800026287440527368) (lf 6510223437) (lf 6510223437)) (node (lf 16577781975) (lf 1153035866970128452) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147990677) (lf 1135012669415194648) (lf 12147990677) (lf 12147990677)) (node (lf 1007677) (lf 698136016694919176) (lf 1007677) (lf 1007677)) (node (lf 6510288983) (lf 7969885230639977381902) (lf 6510288983) (lf 6510288983)) (lf 3424537)) (node (node (lf 972878684850651272) (lf 810740302507048990) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 13758963909) (lf 2097307) (lf 13758963909) (lf 13758963909)) (node (lf 141302345441489) (lf 130853024677926) (lf 141302345441489) (lf 141302345441489)) (lf 3539297))) (node (node (node (lf 2617319431) (lf 112161729380387) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 98967724851252) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663115) (lf 8781325793804024987656) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1153029267886997542) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480971) (lf 756690509505986584) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 900825490670551092) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 9003083039456151584776) (lf 16309215443) (lf 16309215443)) (node (lf 1693418338057388088) (lf 8560262136579375169606) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 87421443301511) (lf 8264852999531353325596) (lf 87421443301511) (lf 87421443301511)) (node (lf 855787295240175770) (lf 698136016963354636) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 15101272265) (lf 118757188632596) (lf 15101272265) (lf 15101272265)) (lf 3326245)) (node (node (lf 990895282651873428) (lf 963865988372807710) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14430052551) (lf 936856485035114564) (lf 14430052551) (lf 14430052551)) (node (lf 1990891) (lf 127556503011396) (lf 1990891) (lf 1990891)) (lf 3441021))) (node (node (node (lf 13355901063) (lf 112163273687116) (lf 13355901063) (lf 13355901063)) (node (lf 130303739076749) (lf 918834391085056054) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 7969732104954111623176) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 1153029269094957112) (lf 16040911023) (lf 16040911023))) (node (node (lf 663561) (lf 94569275523096) (lf 663561) (lf 663561)) (node (lf 135802505322663) (lf 918839889314283574) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269854691524) (lf 7674737324360576057356) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17249001711) (lf 1153040265822011472) (lf 17249001711) (lf 17249001711))) (node (node (lf 7896026202252887867526) (lf 810743600907714588) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953575607) (lf 747682759824424974) (lf 12953575607) (lf 12953575607)) (node (lf 120960373571738) (lf 107762206408726) (lf 120960373571738) (lf 120960373571738)) (lf 3178821)) (node (node (lf 1368227) (lf 963875883977457694) (lf 1368227) (lf 1368227)) (node (lf 57730333745223) (lf 1044943973456347206) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 129756331606096) (lf 16443580645) (lf 16443580645)) (lf 918841536568459288)))) (node (node (node (node (lf 1335435) (lf 1008892084880957468) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 123156846411872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 110514274869385) (lf 76974940848136) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257863) (lf 134156391448686) (lf 15638257863) (lf 15638257863))) (node (node (lf 1006739467) (lf 109964250579016) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 918833291707646004) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 9002893888271801679880) (lf 16040681671) (lf 16040681671)) (node (lf 139104664576181) (lf 7969885260326791331908) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268876947) (lf 1008901984243941400) (lf 10268876947) (lf 10268876947)) (node (lf 106115288703129) (lf 1135024766727454806) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415255) (lf 135249460641806) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 1153055660595642472) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462601) (lf 963875883843239964) (lf 101715094462601) (lf 101715094462601)) (node (lf 614467) (lf 13288824902) (lf 614467) (lf 614467)) (node (lf 6376054815) (lf 1153052356557783062) (lf 6376054815) (lf 6376054815)) (lf 3359067))) (node (node (node (lf 10000343173) (lf 11544101027) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 112163072311372) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906121) (lf 6124985639985762959368) (lf 128107668906121) (lf 128107668906121)) (node (lf 128108541313192) (lf 9002983975657512042532) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112711552835717) (lf 1135017070347386952) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025317) (lf 1008916279371497544) (lf 134702591025317) (lf 134702591025317)) (node (lf 663625) (lf 1153035862943596552) (lf 663625) (lf 663625)) (node (lf 7986913385) (lf 1153040265016705092) (lf 7986913385) (lf 7986913385))) (node (node (lf 30238650343447) (lf 7896125281440327368728) (lf 30238650343447) (lf 30238650343447)) (node (lf 417819) (lf 747682759421771784) (lf 417819) (lf 417819)) (node (lf 5973401625) (lf 9002983963562884136974) (lf 5973401625) (lf 5973401625)) (lf 3440925)) (node (node (lf 1302683) (lf 1134999475678314526) (lf 1302683) (lf 1302683)) (node (lf 125907571875973) (lf 972867689868099620) (lf 125907571875973) (lf 125907571875973)) (node (lf 140752589652176) (lf 108863999754296) (lf 140752589652176) (lf 140752589652176)) (lf 3285391))) (node (node (node (lf 4764852231) (lf 117659287601187) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962468488) (lf 117659422523478) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 101164197019656) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307497500845) (lf 8781541983078813581350) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745222791) (lf 864776900562878488) (lf 11745222791) (lf 11745222791)) (node (lf 93696104703966975552176150) (lf 1135012671294242868) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564352149) (lf 78074720927756) (lf 14564352149) (lf 14564352149)) (node (lf 14020088513050675347548) (lf 1153040265150922822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 118207768879239) (lf 918826693429919772) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559221) (lf 828747552983023628) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905540248) (lf 17181081620) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3326247)) (node (node (lf 10551816850382935736334) (lf 864790095105261598) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 15503909063) (lf 1044942873944719428) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 135253084520516) (lf 1990819) (lf 1990819)) (lf 702645109250031640))) (node (node (node (lf 1677795333) (lf 123158389964896) (lf 1677795333) (lf 1677795333)) (node (lf 1062952877763674252) (lf 109964049088584) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 1153011673687425032) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449944145) (lf 1153030368606601272) (lf 7449944145) (lf 7449944145))) (node (node (lf 10134659219) (lf 1008898685709058072) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 7896107283534492270646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269451923604) (lf 1153040261258608652) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 17181884606) (lf 9003074071839315427408) (lf 17181884606) (lf 17181884606))) (node (node (lf 13745439023113) (lf 918829991964803100) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292335) (lf 972862741193359374) (lf 12819292335) (lf 12819292335)) (node (lf 6510321693) (lf 127553416003606) (lf 6510321693) (lf 6510321693)) (lf 3342661)) (node (node (lf 1315079680977813508) (lf 7896107270340352737310) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729796874309) (lf 1098987168984891462) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 17181573200) (lf 15906676933) (lf 15906676933)) (lf 1008913529116033048)))) (node (node (node (node (lf 1089541) (lf 107214061944862) (lf 1089541) (lf 1089541)) (node (lf 1324087979878400006) (lf 12886327464) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 128107668906183) (lf 5534662808028219293704) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911015) (lf 17181868148) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 123158188548192) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 105565331505206) (lf 16308920467) (lf 16308920467)) (node (lf 130855844004038) (lf 8560181037701221892104) (lf 130855844004038) (lf 130855844004038)) (node (lf 16980549813) (lf 9002902928456405270596) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321931657349) (lf 8264952076524132401176) (lf 86321931657349) (lf 86321931657349)) (node (lf 864792845495992488) (lf 8265105225299742343240) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804116066455) (lf 7231871352502177021966) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293449) (lf 1153055660998295662) (lf 3293449) (lf 3293449))) (node (node (lf 119307280490633) (lf 7896125283639350624284) (lf 119307280490633) (lf 119307280490633)) (node (lf 1663171) (lf 14496522328) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 129753378816036) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 112161460944931) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 963880282695057480) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 8781316786604770230280) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906726091) (lf 1153051257985663012) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 1008918473160097859) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 1135019267961356364) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206729) (lf 9076770936559321677832) (lf 15101206729) (lf 15101206729)) (node (lf 7986815033) (lf 1153052359644790852) (lf 7986815033) (lf 7986815033))) (node (node (lf 47830836371475) (lf 9298122867041077215256) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548459) (lf 936833943771676680) (lf 1548459) (lf 1548459)) (node (lf 5973286937) (lf 1153051256509267982) (lf 5973286937) (lf 5973286937)) (lf 3359007)) (node (node (lf 10478020865789331144716) (lf 105564660285470) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8412634141899923931268) (lf 882796796832153638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 129754720993336) (lf 1925349) (lf 1925349)) (lf 3424633))) (node (node (node (lf 9597689991) (lf 138550008840259) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 105565197271092) (lf 15772000427) (lf 15772000427)) (node (lf 100344237589254090412032012) (lf 118756383326216) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1067481769849749676) (lf 8707836071577133973542) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 122893) (lf 9297861658262689251352) (lf 122893) (lf 122893)) (node (lf 105015777091751) (lf 9298059832039456702516) (lf 105015777091751) (lf 105015777091751)) (node (lf 16443482329) (lf 108861046964236) (lf 16443482329) (lf 16443482329)) (node (lf 114852565098911132447113276) (lf 9003074066341757288518) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 118209782145171) (lf 810742501396086812) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 972862741059141644) (lf 12685058221) (lf 12685058221)) (node (lf 778315) (lf 7674737328758622568468) (lf 778315) (lf 778315)) (lf 3506485)) (node (node (lf 86441664369572064459407374) (lf 8264952079822667284510) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1646665) (lf 1107993268728021060) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 127556637229126) (lf 7047258149) (lf 7047258149)) (lf 107214061895704))) (node (node (node (lf 110511187370119) (lf 918833285130903604) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384971431) (lf 138551351410812) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 7969741112153366380552) (lf 130306960629901) (lf 130306960629901)) (node (lf 893009) (lf 9076734934150581715000) (lf 893009) (lf 893009))) (node (node (lf 14161207443) (lf 819749700382408728) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9298077847537477845046) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 7231799294908138962958) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249050817) (lf 9003056061838852423768) (lf 17249050817) (lf 17249050817))) (node (node (lf 48929945346057) (lf 7527082315773431414812) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564847) (lf 10403086356) (lf 1564847) (lf 1564847)) (node (lf 1843421) (lf 7305658333195195957270) (lf 1843421) (lf 1843421)) (lf 3293511)) (node (node (lf 10773348927598900822020) (lf 8265060166213724373022) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729259970569) (lf 1044949473161969744) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 134154915053656) (lf 15369543845) (lf 15369543845)) (lf 107213659275292))))))
set_option maxRecDepth 524288 in
private def p28961 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbc1a742e185c20d3a11bc1ef046d42b62f88634a1571dec78450338c1e40ca854c63d0cbd429e20a862ea14b0b9411b50a187264282810d0210ee1428e0139084a143009c1d5509f83d6183c1678224a13b07ac30882249fcf18647f3509b872a07ac308822507964266164909789f61ad284ac72121271dac3c08f08a1230e5430684fd0795423e02281aaa11b0e040f2508b9f321dea841d0830ead42263d08754a10f1c1c3b750858726179c1d550838ed61e041e450818a8e3f8283fc07b0e3f1e8438f507d8332018404842fb8c4201941ee42f985f20d0c17d507b806a412a83cc5ef0c6940160f49004a0df07ac83747cb8dc21f2c32d507786ea3da283ac51507b941ce003800302d141c6001816aa0df181c02c8224a0db093421b8092858f081c09882c3858e0cf4161506b879e1482834c1230b1613ca833c4c10cc53e861bf8fa0a0cb109c2f8862e82e305c46a481851b7505c60c181891a9d05b60b8800f02d9418e22384a0a0c303dc09946638afe153c2d946618cc616fc330505f8dfa1be282ec4a5093e027c06d505b8b16073226dc4db0add416604c80baa0af1a0c35150558d0617ec35141e786820cec0f35053819e0072828c37705e53e062eb801c83a306d40e841fb8bee3e02015c1e9005607ea0e8c58b03a1413e09782c0a09b026406d504b813202fa7abc1b71eae15ba824c11b207d08e63118238a08f0dc47d550458aca127a821c57f0b65410619f834507191d963e08764a07f162c794503d84e609ec12e80bc9f470df47d1503b836a074281cc099017940de0dd81b5017940d60f8825d003940ce16682248ef30dc41c347078e0e1de41e4503189961a32817c0110bb13c2630883c9872a0f22749ce930d8a1b0c7444e939d261b24784502d809e0174652502b852a0d3a740c6bb0d723a02814c1ef0c3e1762813c7510e35409607c8132a047017c80147498e9240863e3871ca03f134c2b7501d84b60a1280dc5d90d1215ba80cc6130c611f2e26f900683ff07a47c781fe8e2315f480c87cb0e221e942d050198afa1b5a3dfc7cf0d9a1c4e38987bea02f15d436b43a987260ea21e2c395078940563e28778a02707a40fd46d98da61b62808c0610119135626a856ea01f017c03284a08daf1b4c36b500d8da60d4c36c500b8c2618ba804cbad173a1af45d05007888e120a802c2a50bbe00bc0fe500384b6027406d5001a00203b406f8d0ca003335c0738ce09fff1a7c37440c587021be2060c0c1000a03127a2c3791e893ff62c383af09053fee35986f69ff306cc1b6813703b53fde34d86950bb107960db81e49feb0dd438086f70c360d742c186eb0c7a0e427f9c7011fe30dd437c4fef8a123fb67c987429fd7163437543918dd21bac34185f50bb10e3e0f680390bfa0adc1238218812b0e4419d838e8127025400180928e5f1f043974fe986fe1bea7f3c1ef05c6090c11b4fe58bbe07ea7f1c4911a291bd61bd86f49fc3132429244e98a260f7226cc4d909d215ba7efc09d04fa036a7eec2e70d693f6e14e834e9fb3161c2424fd7852a0bd27eac39b03da011c00e4fd3899215ba7e8c5870add3f3e245851b0add2df65be856e9f9b17fc02383be8eeb1e843ba4fcb8f8e1d227e4c6830d693f1e07c834e8e9f144c35a470f8e1e1d3a050c1bb01413f1630e8625050d3f0e2c08447097a120a3d7c49309220a2a38bc7450b461c5c3d74fb38afa15dc547473f9f661cfa7e0c5f90cbd3efe11c861f0c461bea7dec623046d3eee0f782389f7303f40b44fb781ee05a239dc5850e753ed61b281ce9f671f543d14fb1825a046c00e4faf822e049c00e4fad8b9e1a8a7d5c25b0515073e2c581ce9f53161c2784fa7892a12746ed4fa59f2a168a7d1c1b701b2079a7d0c6710df13e7e0f7862504713e761ad838c9f37132427b4f9186ba0e323dbc1b51f211dce08787730e4f1edc3934f998f8e1dc23c6c7d50f193e5e39a87a49f2b3ce43d24f938e261e427c2c1b51f093e461ad81d09f1f1dd43d0874c9f1b16342434f8b86b23d823cac7710f8e1e52797c58f1e5d3e263ae87c10e6d3e162c88f849f0f096c7ac4f8586d207427c1c69306a61b6a7c0c63d0cb93dfe3ae87c10f9d3df612d82869ef718543174f7984b6195c10282728b9317bc35185c90c5d18e631c86c30d8a36ea31ccdbd0d8e37e231bc6370b7a18e27bbcdc31bfe1b247044f7584e20d3c0fa8291055d3dce38a87d09ee3028c3238f609edf3ce47ad4f6d86b20e1a7adc3511eb53dae18d83869ed30c5c7994f6786920a3a7b2c0b503a13d8e0f881f3069d3d8612d82769ebf0d9c32c86ec9e931b4c7a44f5d8d721adc6fc4f5b8da615f434986da8e6b1f3439a4f5984020d7c1384f5781fe07923adc7cd0eb53d561cf83a10add3d4e14a8f5184b60d7c1a74f4f836215f40e14f4d86c2048479447198e321e342844f4b85260b527a4c57d0db53d1e09481ae9e8b06dc0a881e49e871d1c3a8c7c50ea13d0603e815503593cfe07b801c9e7b06dc0f34f3b899213ca79cc7cd0f953cde3ea873e9e6b0c54799c357070d3cc61af82729e5f06d405c873b86ca074238ac7150e753cb61b48591039f06d409181ce9e57173c2e381b703ca054c0a886b49e5306d40e745a7811206ba2d2c5a70ab21692793c645069a15ba792c44d093d) (q (ReplayFast.packedGroup 6 0xff41d5519d8d0e0a828cdc06d05c608da15dc0430bfa0aec10c51998f1e14128cbc5df005546563218266a327009c03d51918916463e287856ea2ab45540fe518d891e15ba8c5c5eb20251ece2f884270f654626023914e8f6701043d951878bd200aa8a7c23f229d46162f89170a30712642b75181849217cc15a8218a2f70a9c8bd517f8bde18ba8bec5eb075145ee2f481fc889311243225179852a0bda8bbc60b044543be877807aa2eb10c431b51738c2e107c31a50efa1de1c728b8c415077d18963128234a2df066480842a580620a940fe507d886e00e4125907ca2db01641658224a2d717f410c5169852a0ddc17b51678be6108c30b8634a2cb04a479d5163829a04028b0c061032e02428afc24b0072018c8a7515d806617ac1d582a503fd456e02e8611044545661fd9150a2af133408051558e961c9c0875153807209d28a8c5eb20263e3c1d5514f8c3217cc11b823504323d4c10b514d8bfe08628a5c359070e0d1413b5149807610a404751478bfe085a8a2d0ef0ef5450e0328423011d450617f82f9059628ca89fc12106c2163c794513d80660eaa89dc61100ba3efa1d3c031074d3eee141861f1f753e0e1418f82a27300740ad80da89af138426b513786220e1a89ac36f071144ce2d087090f4944c614a82bca25f0a74818512d84c61762895c569094544a62f78630a11715b425042efa1160bba887c5c70cb534168878d04a24f0dcc79e51258c26448e2f68630a2430dec1a746e58b061b9215cc2b909dd447e3cb8732a23b15fc278511b8dde129288cc6811b35445e80a8f0895ef047408049e593ca27dc09b8af693cb04ec09c89e4a22b09140485113807644462f883bea21f039c6cd510d852a0afa885c35b1e5144261b981e0a20f00c484251058946111c881c09b0179440614b8100a1ff0914031808ea1fb163c0e650fba1160f2a87cc4f10ad2120a87bc3bf0bf613ca87ac5f721a543ce03287cca1e3112c0504bb5976a15ba877cf99075524c6297853d1261439e3038222a1bf18741ee4fe580ae3f927dfcfbf1e11426e2fb83be9feb15a42504fe59e1218447dfc7810eae088a7c1c61f04693dde01883aa9ecb15fc2db4e8187023cf2000c727000105ae0b5816f06f23cf23eac62507b91f3630b83dc8f83017484d414782f6051a3dcc1ef1f7d18e631c8f768f670e6c87347b1809e088a3d6c6b71d0107a60f48fe48f573fd47f941c38362070a0ebc1b303ad07760d981dc8f43163c7b246df8da61b7a0fcc1e903f107de0f481f683fb07a40fe41c5836207120e3c1b1038d06fe0d881be838306c40e043a787260e9a1d6c3930759077e0d981de83b706cc0ed41d98366076210fc1eb043d0f2e1ca83ca844307ac110479f8da63e0a36dc6d30db50f361ca83cc8dbb1b4c36e476d87f6437a3b3c76d0ecd1d163b687448e7b1db439e47998f5a1e623c5c7ad0f551dae3d6878a8e631eb4398470d8ed61c32390c76b0e411c2e3d0870a8eff1e843bf47898f721e223c2c7b90f091c8e3dc87228f071f043c1475d8f821d72384c7cd0e111e1e3e687868f2f1f543cb47618faa1d822ddc7b30b751e763d885ba8ac31e7c2b047978f2e15823ccc79d0ac11c263cc856080031c24000470b8e160002386c70d0001416e0da905a85df015c17750ed8a86410a836c1a320d9427602e909c85f70e7417d50eb8bca00aa784c05d1e1143a61b88f6c9fbf01a47ef473b836a1cea080c1b90201099e0f88266846b07bc11a41cb836a072a0e6c1b50399074e0da81d2843707b410d421983da086210ac1ed0429085e0f68216846307bc11843dd873a0f72150c1f30541084e0f6821283c706dc0f141e1836e07827a4c3551e910efe1cd83be85cb01b417250c38c42430a7f3c06d1fcd3fee1bd8ffa9f3f01c47cf4fcd87363f327afc58d1ebd439e23883bea1cb0d241a282f4a1c7132429047cb8292007213dc5f50f9509d613a833f04f543861fd879aa1bf00c43cd50dd8266005405d50db88420e7428982faa1b318f432d50d78aca1282858c5f721613d4e1bb8f528eaf1dac3ab50d585b60d3a869c44709093ef631e8f2485cb07bc1788fbc846707bc172862304654296223849e89d707bc85244db89d6136a1d5c393075508960f58224847301b40f782f10471434630283c8a19f008c0c2807aa19b034400e479b872617741d547918ac21e443e0879aa197026c2b750a58c464292864c63f0add431e3388fe8a18b408403d4769833a1da283ac06f20e9135e26b856ea1870e74037851f07b943062c384f28f77111c2b747b58f761ed285fc19f0ed300dc04843398faa1da419c44898b0e1222853c617214d088e0f58222a17b17b485450bb8e421dac3c083c7872a0f1a856c19f215700dc046509380ba424c84e44f98326024227ac4f50ac613e2844c05d2111424e84987568f8f17bc30a86308ee31dc43e3805d2155420e308805d21051f161b782f3067a0e1a394c619048a10bc8564147806203d41d581470ede1f1439450b98ad21482858c39b008242c2844d091211240ca84ad09500f542de22384a2a06707ac81950b58d160d3a83ac617073a107c83a50b38b96173400e5089a1121dfa858c47d077d11ee23d84690add429e2f890a6a15f14642b744e9873a185420f84e885df18241e442eb85d6) (ReplayFast.packedGroup 6 0xae627881b9036a159c2b582b902654a862fb9298a10f00b484383aa9f0306e40dd85d51f014a7e2fb8425253311bc1df517f8dc213ba859c0511803062403d4b87837206ec8594b83897618ca5b0c5ed086218ba5a2c5ed0c5d1c1e5d2870716c22d142b5856716f700ec01b84f0968b1c1c5bd929706820d3413b8b45170612545c2c0df165d2e0e0768b3e96c30d041a682770e0e2dec94b8b33168a00ec5c985670ada00ec243803708b62d845c1867f17092e0e22d85670ada121c219849115022e0c1f28b870c2645fc6004b61a53210cc2488a8116c24a765cb83e517414a660768b9a96c300ec01b8c010c2641e40da8967006e00e41a0834b0106093448282bd0216298a5a2c56d0682159c1a58b2d007600e401b84870cfa2d843098c0125322d1494d843720f2020c126890516ae0af41838a62a537159c2b584f0a533184c21a917ea52f03a45a9527781de12545ae51a38c264192600c5670ad613da5f8c039171d0b8e171907297b3124c6004bbb8b2a49da5bdc675174d2d8e30c823490a31dd41d647078e0e0d041a6827703720d1c0dd8b7b10a2211c14381ef003a2d8c5dd839b08b62e4a5b1c1b5100602ac5b14bc7873a129a5ddc67516c92dee3838341069a09dc2b681b9068e159c0dd8487073600740f78287108d2d6e0dd81b701b51c1e1a38341069a09dc5ad8707050a211a400c1b903762dea383c80106820d3413b8b5b0ada159c24a8485093a12540dc81bb177621445a2845907363f545e18be5003a366c308805d0b8a43ac1df874707be1c1a5ddc4950cfe2d725bdc21703da170c00e4851837206ec428885500392d165a2845908aa2d625a2cb5d08b62f3a400c341069a09dc0dc81bb168a00745b181b510022dec055885096f72d8c2b68567090a125406f8b7a968b0d041a6827716b62f1c5b1839b073a2f645f8802d0c2201745a28bbb0bd6404c7dfc74718271d441114b458b86085c7df8c1304962d127dfcbc7073a2fc402e861107362f641f28fbe96b715b40dc8567037607bc00e839b090e2d6c8d18b62968b03a45a251a3836a2154055880296b7159c2b6839b090e4a6442a929b252e159c2b6839b090e215494d8b5908aa2d74019839d16b617942e1861f0682192c43086ed234640648bf8b57048a0f7c2189013165a2d7c3a68051031241fa94dc5c30736116c33e8bd5203209140748b3aa533170c1cd929910aa116c5d98217047e19f45ea529996aa085c11f92978cfa2d82423c1b90376211c422801ca52b04e40ec4fff8b120d8c7ff52938bee17d427752918b16027c2b7528f8aee478a946cf85007a497a945c15d02c60072944c4c90a8a13c2943c26105154a161cd839f09014a0e34b869d0bb105961bc816503c94a061bc815103c149fe0a981e4a4fb3e5c2d1527b816a074a93cc5690a4949de0ee92758e7e1682933c54724cd49ce06384a6a4e3111c243526f9d4a32b41f38ec4845b08b417c526d86d21ba2912c5912449497e2c8925ea4c71644931526b87b2129a146c67105130a341a28288a0b7048c82d524186c24902934c22705f1491e3599246a4cf048c278526586fe1be2931c12124bd49862c186fd0b6d497e1b48f28a477160c91d525d8146072a92dc5750f3d49661ba8386a4af1344080525586e23daa929c037011d494625e85b2a49f0d74375524d86b6073a925c0690461492686187d505e9491e0ac82f6a48b0dd437f838aa487113c05052418242072a91fc5f9042d47be08191eea47b0dc47b4523b8e061baa91cc5790db948de34591aaa46b1efc7a452338e0216da8e4c57f239148c61ad903ea45f089c143522d867e0cec19e8227050e1bbc17a522b8d264032914c5fd0bf21bb2913c5890dd148961b486eaa447111c24052218452007290fc22f20a144de1b79136a43b1a4c906521b861e0e1a90cc201052e0af2900c58306ce1bf41bd86eb0dee1be43279200a42f18643175215852a0b02909c5830dd111763b5845ca41f161490752118dfa16d2907c73b1e5200f405681130039483614991fea417087416951ff86a647fa0efc36d0b2e051435481df05aa48263b28742a40f17ec1df52058b0a3ca2901c0690515480630d8390a3ff0ac43ae87cf0db547f61ba91fb86b21bfc1c651f98dc209ca8fbc201057d47d61ac91d4a3e7132429151f187ae17628f7c68f058147b62a585b4a3d701a400e51b98b8246e28f4c7d10f1616728f3c52f0b49479605181f504e1478e08581c2a3c33ce43cf51df858a47761a48272a3b70e1c1a28272a3b30dd4380838ca3af04bc79451d586e20e328e9c5852215474609d82d4a39f15448e6c57f0b69472e3808f9d86ea3e728e4c5430b691dae3b587d0842b17f410a51c78f9e1c4c368472d8e6a1cb28e2c5f7238709c48e0c25f0cb546fe27984ef237b011484d51bb8bea1a8c8dcc5cf0cb546de1b783091e6546d61138284a36717cc10a4d7f86de0c441c54c479afe311c02e805b1889311e6bf8c7b00b2311a6bfc04d009e01446bf51b18bd600aa8d7c039042d46b6879842302b20242879c42321e53cfe0338f3ea35703e41504fbb80d23eea8d4c5f30c65469e0138189218b431484251a5804e43ba7c1c0691f05467e011919e8e931d240fe51818086460289ec5eb2279468e2f78243203146861ef862ea33f))) (q (q (ReplayFast.packedGroup 6 0x4382119c34d068e08cc90184ea977b01bc2904bb7976e13b43618bbc97ff3f545ff51558326022a870c5f904de085a854c477206d3f567ea8beca117000c01a802a8b8b06e40dd85c4a043017c845500f8ada403a602c56d201e00aa5c1d021219d2de62f482ab22a92dae124917296cb3d0c8094b5d808211c481b4b4f869a0d040da81bb017a030401f827287930f9c1e447718ee245f25a1c035011d2cb60dc81bb03de01c400e48978ada06d42b381bb018202ec02084808e0f06e40dd8b648c4b15f41aa86dc8ba701c4312410f821e174c06e80e1167d174e59680e516b9043e5978b4f01d62dd2000c001021d08660158b5301be03a45b5805f166500ae0158b83043210d45a98b7901be12545b542198e0e00ac5c1883704320d041a68b4304e2080c5c3820503da3e042e986510bb20e74123824b068e0e1c44b4b438e0e00ac5c18837043206e41a381bb168607b42fc80390496086c00e839d1e6a225e954889696871c1c0158b83106e2e4c0158b830e0e20dc10c85d316a630141a6834701be2d0a602c453171e2e4c5f8c0330bd646848d84b4396d62d6c24a8493050e091494e45d397061c1c1a0834d0056174c01c8271168642a441b8219068e2d4c5f88287048a2de25f8cb5b01be2daa5bccba717412d0e38385f506820d3401585d3007209c45c185670cc2130c37e86e890732d0c41c83e507f62fa25a1cbcb17aa0fbc5e84839980a2fb22e9c1b90376174c2e2c5c30b8a00722e9c70700562e0c41b8219069a06e41a081bb0ba600742e8883904962d0a41cc1bb0372174c00e85d10e0e197c5a981bb0372174c00e839d0e0e00ac5c18837043215b41a68341068e09c411e8b79107246cc41b849501be2dc25bccbf1092a037c5bc4bf1873a15b441dc34d068e46ca41cc39d069a0d1c41c828710d60f9493b4839873a0d341a38495050a21ac1f280df16e5174e383834d068207b42e98b42906f17dc01d8429253108661a68341043207b4138883684330d041a6802b043200e4138801f25364a5c5c18bf116a62e4c8cb874d0eea43845ce843314224a742488ba6843306e40dd801d0b8620e441d8218a5534a745c9483b80560d1c41d808a90730d341a08271107130161f18c04a5372e8494bcb8300561c1c2b6834d068e17b421a86330c26186430b91b3850e2d6c25351a19f1e0ea28cdc3eb07ee2f2a85ec39d093d42260dc81bb073600ec00e4fd587c22f525c2c3e122752e0e5cd80ed16a52d960f6803900392d261a68347037606dc06d849d050d20ee7b4883a907306e40dd8837107200725a1c2710cbd20061e092a6805700ac40092ab167d200601592ab1692114c5b2802b10022d0c383856d069a06e41a081bb165a115c59d8fd504e22e125a4c70716ca00ac4008b430bda15b40dc856703762e0c5968b3d21122cd47ea8483167600b41f092a70c7a196c2508b4d0dc22d242f383a90ede40547848b37047e3e0a844c801005615b424f8341069a07d4138870716ca00ac5a185ed0ada184c85e8ffd0c5d41962f6900a9f5b18643184b85a17a127a5a1d2ab1685200601592a90c2e0e742b681b90ace15ac0dd8b851f5a07b47ea801d0906010c400841f09e13eb638392a9170a18f401585ed0ada0d341a0856704e2429c241865e970b2e0c0158b3f0cf62d1a5c1c02b2555200638385ed069a06e41a081bb0c7a197c3198271040607b400e402b96ca2e848448707069a0d041a385ed005609c494b8b2d170618c411f8800970706ec0dc8fd5170e080c021917525352d665c3862e969700840138b589673186459c4b4197260f9c5cb48479f5a1972015c707108e4a5c0154b39848618c2598c56d094d21462f6865f0b8e18ba423c5ed08de197c2e3906480574224596834d068e00ac400c28716b62e12015d0890e0e17b459688470cc219742e381bb0372174c2e8801d005612ec31981bb03721c1c2f6865d0ba6174400e85cf047e012409886a280572cec59884530056090c5c1402b805608fc400402b9692179c0168b35005621443a64b3196762d242f38b47069a0d1c2b3856b166e0a1c5ad8b2f00aa2d0459b8b3500563d0c8bb4847967617b41a6834716622ce41438b4d0dc2159c2b588471683010c27b480186820d2c8d9880100860b0259cc61925612cc62f68b35255e468495b92af16622ce45a64b318ad6090c275919b22ea2d2c59885251682140450a4b3996721b845a48b610d8e2d0295bc34d036a0d1c14392b581562572957cb350c02186430b8b37167a01747df91b0a34346c42f5802d0e9a1dd48d083a8a1131c1c84492af25514ace95983f107ce2f42959cbcb07fa2fa25aac02500422d52957c5ed2152184c25d862ea5532d945d05089a1121254954508996ca1c1c1a0834d04e217e49578b430922184c2fc9089166e4ac611f8630a1132cf430985f90c624ac45a08249167242245a586ef16994ac63098b60a55f06ec0dc8fd507be1244957900b16854abe1ef92af07ce402c5f652af87be402c5ea52a589224abc1ff83f325494abe59e83e516754ab695683ff080a2f3a956cb3f07ee2cea5d3c679174d2f6e33c8bdaa4ef19e45f94b65966619e49568b6524ee4aa2956c0e916654aae07780e916b94aa607180e9169d4a9e2b6849ea54b12445e552a3808a4182814c63d2051) (ReplayFast.packedGroup 6 0x162c8eb47a18b06484235fce930d6e1afc35e8e86856706d43d040f9856603e2596c39d16592f96023914697b30d7491d4bd58b2249b25e5c42f22251f5603887d4978b03145af8f450c361ad25e1c37324fd2f061bf866f04563df25dfc573095a168a5dcc57706a214f42d08f97251d2ede7e690b104e12ed6794903b01323ec25d9c12d03a52ec61aa857d0e6a3ce40e191ef1e912ea61b181290d3e0b025d3c22720a12e3e22384bd09452cee2bd8b3a970f0df406c81e0970b188428c83dc970343d42414b7d86ca483a5bbc7051f412dd62c985770b412dce2c084bd0b612dc67f781da96df0d1419d82728003025c014800096db165c09c81da96cf0ddc8da4b5f87021bda5acc349067a08041394b57850e0a2c04c91ea96ab0d7c8ee82be96a315f40e24b4b888e12f4242447988f2128a5a4c6591fd52cfe1ba837f15552cf638b81dc967702ac0e24479a09a01ac24f446788ce11e42b743318bea40a216cc0270bba43bc30280270bba14dc87d83aa85af0b6419882d681f303e48ce4b31883a2d0a41dd0f30846200488948398be210548b880710f9a20062c38771888e3f4a383c53f0a7a14dc58f4421837206ec5be41fd855607f2010c4bb20c50026004802116650ea65c98b9d07c62e5a010d08b174a06e40dd802107be108401590a9206e2d5c229847d075207bc00e839d16b21c1a1d4d08b084200ac5d2903708fa114c5ab802107be1dc45a48b3d07522cfa3b8c4210056422c5d28b5700420f7c81b847d08a642a4383c83b07522002210c02107be422c5d2806500c6017c10c8771206e2d5c23e87071a09008610c908b00422e948548b57216210845c3806500c6017c68287071072184c5984707a06e114c1d48b5088432e9484581bb036a02ec81b865721622d5c5b790a9004210843838f81011e023459d839d165a094418c86a317522e843618b9c967740dc5d2845316ae008441c8b4b17722f541d4c5eb07511c1e8458ba52152403a210d08b206e2e940dd81b50176195c31740c38bd600cc59d402180420e74061908b00ca108459685c5170e1c1c317842d811a023c0d18250804300245998021085a2e948458b5516be00ac8588b6100562e945ab8b4a96c3466c5f283e5179d2d7e8108b55a1161dc45d2402180422e82216c0210ada0f7c061842d0866422c5aa8bed22762f142508b598ada2edc24f4b5596b22d525abc1b503762d5a5accba5036a06ec6028b5784de02ea5aacc0507be2d2a5a8cbcb177e3f945b84b4b836a06ec05e8453169617741d4911896971a045e74b3f979644ec5df4b3d8ada159c2b58bb522762ec21d4c03307512cee84282ab03fd00860048021086e2cca010cba50bda485c5d2906504322e94010800321524a9a41dcbcf01ce2dc2400cd9b01ce2db2061c0091665012e019918a804300245d2802b2162012c01a883b0041012e5d285ed16b1008659e8b3f16762e1459b4009974a012c01083df20ca030c9538ba500120084061804b16c22d023b8d0a904310f4e0358b48818700841ef8ba51702012a010cba5009617b406180210c2e2e9a061c0c3004300845cb40c380120e7459680c316922dd2061c04b174a185c2f683d30c5d008602580c30ee200840118b51169613945af8b5523022d5c27686c716cd030e3b88025171e2e940048771004e06d40dd826f1766030a3b8c009174a0864854880104320f045d2804b0bda18f45b9865b0cba114c23b826f16ee418c5db80ef17861dc494b4bb7837606dc141806901b52dd60778b7496ef03bc6cd4b73801208645d28b6f836a06ec05e865901752da6009902e87530ea47c7901296c3109c9504b45854a060c83f874c8013000c0158041168a2e94025800916c200fc00f8b8f22a22e4a5b0c619000600ac02092b316c22f02004cb69000600ac5d2804b0012000c5db80e316dd2da65a28003005601040258ba5043a013c5b992b317b22edc5b4871b0ea245dc111861117e52da6001802b007a007c03d80e316d206145bb4bdb868e417a5ecc003001200aa5b9c21d168a000c0158ba500962f645b980098c2600225b9c21d00062edc071913b16e520ee001856d10752f66001802b008215b45e0883b96c2184c41d4bc197820f9c1fc8be497832f2c1f68bce976f0d341a3828716b50026004800b0bda0d042b3863d0bb249dc32d80b70cb92d165d2804b168a2eda152c5eb05492ede2b58567000600ac020803d09e12d1630b841f16892e9e20d862e9703185c5a2404b80e62e9410c804b07be42c45d083ff255a4a945ed4b7d83da00fc00e404b97421a040258b8101c62df25c0c49d09222dd60718b7496d3038c5b44b7d8cf215b42b3856b17b22df2025c21900e62e945d3804b003e009c0128023176e12a45c08bb388fa2e4a5c0c1b50376030c1378bb3170242c42728440976f2e940da81bb252e030c1378d9b17662e0494f8bb680972e940da81bb00961a0405e90a901762f0413787772532366a5e0c45324064a5a025c03f0006012c7e581e9171d012e025877b21a22e5a025c1bb036e0144027804b17822dcc14180da8f373e643cd52998e1e07a294bc47708fa2f3a93bd2770dde0e4293bc347069615ac34686e10ded480e2ee83a8a36718443d851b18d6614a28d0c411254145f67d286dca1c311bc7e64fd5807e)) (q (ReplayFast.packedGroup 6 0x45ae01f916aa6af1074291530d87420e6c27752478d3e491a230c46114fa11849ab930ca6bf1bfc7d0463f8c7e129a923c363248e1bb29aec00d000602fa965c20725954d6e2c384870ad213da9acc21700720af29abc315142d4c369868f3386fe3cca94fc671253d4d5606c8b87088e19c4863935389464c3c25d90c2a6a3098405790f080030d547a7800116a1280e09d813714054d3e2e785c70d694d361d78fa88c47188c35a427f8dde09fa9a5c26124854a1e0f881ef050d48868669286842f0af42fe8216a22743341429243244109fe13f82f48cd719ac88941618b8e19720adc16102b60072943c289250e08bc00e5349951e25ac9568b50a68f161c7e950b3888e42ca8cac96b01562a1a04ec09d23294b4e2c881b5244a4b4c31e80c4a68b4c7c04651d18d5247429a1c4c909ee13cc2a290b0a68313442b752bb9eaa4aea99fc743267b1cbc0c651f18946129422691f0917b22f4460801c8bfb0af42fe82c0a10b0a5484253398206497a36fc5790c961b7a923c2bf0bf2491a999c7430e5e062a98bc06702d14c362308a58a5bf010482c521f888e120290bc2191001462e1b98f688e731cf498b446197da11822afc61326191186999899923164b7c32786550c8e4ce47af9333267a487c100835f114624b4588857b015612c455880091ea62bcc230932302060b141a18bc1242d118639987391e6e1e24230855f1f463fe44f8533da43e080418c933925354cb62618df696e3165c5b8472d8cce4cb20c8c72d03214cee826800320714ce634f918aa5bf462c1af869f25bd053e0a781e2a66f0f3c291521fa66628ea0aac155243d4b4e5af80c50c364b4a99ac6ff23e94cce8c586ff1ffe462a998c35f041a4bca1c5c37307154cbe37c86f70cce43ea996c66d25054c8e05581c0a4cb0d5459d518ba4ca0dd48c5530586aa3d3a932d3050ce24c14991870524c94c9e0518218a6474c149918309062a4c9c12d932b8ce2431c31191eea6530f9464d5327a5ea4c12992c49d0a4d4c8e8749304a64301e429f818ea60b4c148c5531f80c245c298ec4b108c14c6e1ea91f2a5f3028c97c531982f6310298bc7d30dbd4c560f280671e7904ae1af812b0166072a982d305062a2892989d05303c14c462b284a6a61f111c253530d8c2a1bea985c3cf093d4c261a48270a60f00d4046530586be0e1c558530380be023c980c00501b54bfe6fd8dfd0ce637e297ec6150d6a170431852fb8ec21cca91dc25f24754b760f292dd1e794be638a8b50a5ef0d7c106812b05794ae61aa92b8a5eb19c47be52f3806a09c2978c34f25df019c8014b55841e2d52976c28b050a187c975c063046d417e2c7905e9ea30df47a852e9816609c2973c13705a94b9609a81e49feb3fd4291529587024a52971c29701ee0af2970c6b30df54b7e2c486ec84f30d7c13c82bca5bb052482952039516165c90152db818a0e0479e92d9892a37da96bc3cf08754b56186829517514b4e7aa8390a5a3431c8f78623050d4b262c4836325914b3e35290c6a59b1a7c7af52cb824a0af2964c69f0dd94b1e35291189f7f01647df52c58ac615a424352c383e648e2960cf7316a149163389244a5733ce439a835f0afa2ec45a886dd0692028c95c52bf84be0d3a3e5c14f0f954af602f808ea577414c79e520f8172483a95cc64704ed414e06a9052a56f06bc0d48061011d41a62a384c920d14ace2be86dca19b035c86652af83720a5c7a840d38afa0d5495681c2819b034c06652ad9ee63d22955c98f16762bf2953c20d20714a962c58f54a5430464095801ca53f06d4223858f0d12127a94ec349050d45462c39150a09f0d84827529b82520b0a94cd28b03c94a5e31e8272a52b1ee40348f3ca5230dec37d527782760632901ca731516480c4e3512d86920cfc1a6912ca4db24f40a288eaa4cf0d2419f82be819b033400e4bc7873e2f1a580c1e51eae05ba4f4c923160204e44f4468d85321a32923c2bf0582010c10b49a18af215f44d0524586fe03647d5523b889a191291cc2970039485e1af8f511ec60a642ec52118b0e0ebc83284eea41f163c0e950fb8d6243ea240c587090147be14391ef0515480e0a281da8d133fa42b786210d12146435a456d8ace15b444b8484a3d73ca48f5903aa25b3d8c896834ea3ef00fc82c44eb80d213aa8f7c069046d47ae01e80bea3c740ec794803d209547761bf8faaa3af0a641a751b58b8216f435a519d84f20b1285ec39f2179466e00a816ea3171c147d08ab0a2e3017c0f151598c9638528a8c3af0901099e04e8266a28f0ebc2a984f4a2330e0437d51138cde176287dc6ad0bb12ed62c58bb4a1eb132c27750ef84be1122873c4bb09114346081868f09e942ce25d8ffca15312ec86950a386ca02e413b46698cd21122842c379069d2fb61b08beca0ff05142cb81daa0cb15a4240505f86be04bc05c81d2a0a3192c91c4279869209e281bc25b04e52f165e18bc485b30f9416c502f836a4a42600c04f18012ffe1f890b2970300cc8ac4b2d888e2e0241ccb2d107107f62f481fc96c32d845ff43c980a20f22810c37b248d403e26492669fdf165c94a4feb86a2478a7c7c35f23ed3e0602790e69d2700cc8a849318a7224c2743c05504452d461aa8b50969716045a54b3180ca2cc2682c35d248930161fe90a297db) (ReplayFast.packedGroup 6 0x127424a8438a5eb12447f852e781fa4aee34582a0a4130db4904528181ae0a22806d25f0226403494052ab836206cc4a752178b1213ba0e6c58f023e0732907c365241d482e09b937688cf0d942334bb38b160d940598bb2a3f7161c85451e586e60792889d33303b5073605a81cca01b4a340664f758bd2404a7abc58b1fa5053e829814f00393d3e310901a8ecb1a9436647438e861d945a4c29306024b9a44fc43321591a1e18082b088cf048c90742b3951e192c54341df836a3d8c2c782b3088e3d5c95d401788ce005c51d410d86ce2d2200bc01708ce04347a78f751efe1c141b38461274e26644f88af30ce20db42308ad506a20a4c44f88a306fe47747be80c7043a077c58a8fe90d4a1aac169868726921d8a7bfc67127413dd60869245002d3db610193ac9e9f3e8400b4e798aa6169a70fc6931c3d2ca6138863d0bf2196a00bc4671561004600b801101b523261bd93b10cce1bea441c64f0caa43ea233d1fb26be119a235c3752711119e08691fb06ea3dfc23392f5021a47ec7bf846712b229342be8461145a0dd47b6446786ea0d64230937308ce260c4d4898f129e1a4c149830306da232423546879ef24e72235c3530eb21f2415793932019119e9b9837506b211842338aeb110e220c4ef8acd26de4ebc79b8ae320fe3de457390c70ce21aac823939d1ef9119e9b9837506b2096c1a88467063611ac3438b051652281c149830316760db439988c98ec2431c33886a524163df2343c3510d263d6c3e8871525562d44051821906063dd2235cbc11ef211ac343830316091a1e7bc8bc104b611847ad87d10e2a2d4405182191ec209c47b1834f0ca2080c9cd91130bb111ae12d84611e9e11ac0818587119208647b0834f0d0e0a048a384f7164618bc2378629096e39e2464c8cd1192096c05b91e5037219c45ab51e5869e1a1c14093a888d72334464825b08d608647b0834f0ca2176434590c688d72c1414988cd11920d4412d8461014602dc0df87370eba0ab40fa867108d606e45ab4f4f84b61a4c7ad87d10e2a2d4405182191ee9119e12d9387270a0a4c8f28f4f08ce4ebc90b51e585260d4412d8941140e042c09b93770e661d649c791e50559119e12d846126f24e3c9938466a6e70dd49b94f7f821a49148fd4467a70e4e0c9c780a31efe119a9c1d38706a20d3c14887370e7a1d743e993ab02163d3c156846703ea11aa8fdc375021a47ec9c153b386020b529c1ca25021a4ecc9c1897a9eeb0d4c7ba82770eba191c3e7900ca753161c2b7846909ed4e0e562938308c22a6a9c1c3550da64e0c0d8835913a22a9c3498f5b05260db418187c90f9e1f4419c875d0e2a09649d45383958a118454d857d06b23dac9c1536b8c8e09d293bc10309ed409629b927688cf2c141498941270e09dc138834f0cae07d4101936b0ae21a1c1408467204a13da343c6870d454e0e48b93831f133e247f54f7f8afa0d44138834f03ea0a449b5869327563dfc7ba536b86a2042c9b58fea88d7161c1a7827308d60a042b75383a70e0d4448b9383154d4ece1ba937302194ec62ec90fb0cda1bea9d7c35526e14eb605b8270a7573d6c4a053a996a2479415753a795aa0c0c57953a5853a0bd29d1c293055d4e8611383771ef94e7e20e808ca2270a7c889539d84b608ac14185d90ca2112214fc29f069d4e6e2ea801b05414e6600a800701794e5e00a80bca72b0d2c81853938c8e07d481b53918b121baa9c7c35116a206fc0858940a4370dbc90d538d86a641427b6cf6d06224d8c47b4f6d9eda04329c5c03501793dae1b98f6aa6e70d6490d4f4f86a215f49b98f4ea7130d641c65385960a248c9bac57d26c54d2639a8b3b162104360868a7ca5c31acc863526982720632086c10d0dfe49a294ec4770dd949a67d08a58a42f042c49c520386f64b828cac36f10b30c3c1c4410d821a2a3a13fc22716ce0a241a4827e821b04344b5420b975e2002086c10d138e082c539846114ce0db47b786930e824d2490180a3242e4652105ca1714b229f41b7885910ba118453383550d263d6c9a487d10146465438a82191e9e4dd4081820aa25b076409a9269174e1bbc94e420b8b0e089c8638671088e15bc35886ad050e0a24266912d219a0ee4105808300914dde1b687611e6e0b440eb821d018e0a1299ed33d0e6d437601e90dca6cb0d549bb410d821a29f2140c4cd09960a8204ec28101390436547810d08c225ac533857d0f3e1f4438a8f4526e9043650b938508c2299c539829312d615f4349830326ca2f0c54586a9246a47fc29585330206169c5414109821204343865387860e0c0c491538585fe0c6c1879364908f17d4423536588c225ac5398a6712120d449ba810b05261a4c9b2538385261a4c08582b0a70305643599080a6ff17cc13a537d8c8e12229bdd34d0ad23ff29bcc73d0fa63d6a9b1d3631eb54dde39a8f391e9e0aa47a453758afa4dd27b8c3550afa1cd479c8f70a6eb3fac48453738e6e1cf43ae87d3055a1b740fa864704e54bd612d92f4a6e349947b99050a0ff0db483f52f5a6564bd29b7c3550afa1ccc3e48f7196a23dc436e536d8e6a070a8a6c04722994dae39b875d05594da601b800f026548260a2859705aa48240ed536786e20e229b2cf8905614d8e3e887151fd51ce62be83550e722d429b0c27704e6)))) (q (q (q (ReplayFast.packedGroup 6 0x22a42548482916716ac7aa48a988a61b5444387d10e2a2d4422c85d10b860e6c32d8dd0910f0d54828482b82a612a4a2187eb0972120a3f5c54f0fd5120e460858709051fae25c84a907360e7421c843b037a1b542e585c30036002c2ea86310112503423086a3026613d22b3c461110d054e2b394411166054c25484af0e7222a20a9d4411166159c2be839d21a216942d185950b2620ac45691f302a614f43f550d18ace0e6c3d287351e724342a21c45708aa4b027b9cf730c4951062b3940d87360e842bf940d09e250fe347810301a550361cd83a12819159e2958567275e22a293bc5af175e49da9bec3550b4a1e9479c90508acf159c9be943f105606dc93b88b30b262004456543f8b2a12f4459537d89061604459859510564d544354567a6fa12a42b39277287e22ca93bc5a91ea9159e254856724ee22cc2d78baea4ef15f41cd83a10b4250043d2868f0e6a49dc982537d8afa0e6c241858111664df42d0543f87361694a0087a50d1e1cd479c930516a2189408180a30c8e4d6a241c39f07364a14241943d8c8e50ee05192c1a582189286ac39b1bb11ce61cf839b0742161c277848109061a3c32380a30e7143467a490d126090b7e16f90d4a87316f42e3865ea86f0f7c2f68f7a8ed3018c3b45435809a00940be807aa867317c0718d0ea8630d6c5da542f8bea1b8482b4bf188ae2fc2a14d4291bf237ac1f58ddca85b50b46b885011bcd50b627f84fd1af543de87b84f08bcb1794809542b8d8a3792a14d4291bda0fbc6ed542988020fa46ef54278c522902a01c583280550960d18090a2ab01848aa43c98c0a0f22a11c0510046060c03d54218c2618ca3abc757044942ee85d807aa83f3e642ee83ff21413d3e1ce8f4ea3270ffc8c9541d8c223a1ca0dcf430095500e1ae9402a83317ec79d5417895a192c8be54158faa504e2458fd2967b16542ba8b3ca77316548be533f86ee4ee28b5c1371ff20c0499f4fd1888e3f420ffc5eb03fd0ade15b916a89f3018401b84f88f23017c046450d8f2214327eac24b1fa9504680a83cca81f0aac6ad540d8afe13baa05c35b03a150262b4856509dd07fe0ff83aca80f14f42d2529986e64a62a02c13706da49d2a01c7030dd13cee2bf85431e7546761af8201233950062be859d1f2a3d229bec7a50e6a3ce45a8862501464df2864d2932192196a9ffc4bf0b654ff60db8800a7f71bfc08653f98cda127a224c64d08914fde329869b0dd94fd637f8ffaa7e7164c29785a0a7e30d440e153238af64c8a16cc05105b12ffe0128bfe8cd3098c33449a18aea26820fec02f03f92ce62f78b38a51f0d44947534b81a24d2a13bc34d0012191c1a08276a7df00946cd427b89c609ea5abd28716ad450609a9140a273019c89c41478726051a8bec57522f949260379248853f06e414f4b558bde2d529f6c51519ad4fae64783f719714fa629e88e0a2c704548b14cd780de0f72610c00d000602ea39fc73f0b451cce2ca87330e6a3cdc3d281dd01ce168a60bcc17184203a466b53e789e613c435093c780820efa322d3c7184203bc686426584ca19129f2c12f23bd4f269e484f6a7b715a42b284f2817f0d8c3764015802a001c05f41ed83da4f6a953c35f04e64a9c13b53e38b221bb210bc5750ae6291a08ec007052e047410b4af7899a2bda9f0c079031d137e14c84dea7bf372c1f38e92a7bb0ffc7515085836e4212950d2a11e514f6e0f88272a097412c0e553d98c8e00229ebc5ef0be60afa9dbc047276d4f5660c8caf08b632329e9c36325061bb29e8c34503c94f3e1b092c305820afc0f692a08b9b0e042e681e4a79b0c640948e78a2c713348b153cb84b609c29e4cfcd05854e0e05589448e2f165438b81d88b9b0e0488c927f1e8a17349c14af7852e2bda8d7c5f9235d458e14b9162a73700ec1df42b5856a4e6a9e3c0e301ce31729e2c6a1057d4f0e2ba85770ae6268a818caad167625ca26fc6992061135626f84d48baf44641c090c303c917362eb85cd0d694f067618ee707e632aa8efc35f23bd4efe1a1833b05894ef601b82c4a74b0dec35693a49f4b16547d24c1781c6037c60b40eb969e00aa070c0eb01c2338406e8c5c81c303840728c16a777019401c808e8e7f1cfc0ed40eb9a1a335c0758c20a4eb165493a81daa77343ec37d5121852a44829dbc35f008201148ce40ed81da33840748c5c81db03b40778c16a76b0d2419f82c4a75b045409290cc8a3314648c153ab82a6153429153a98aea15cc500539d89923f4c2458522a7373f3415b84f4a47315d42b98b129ec73d8c91c834ea72716542d1538f8b2a1e5a9c4c73f03b94e1e2b484a6a70b1e2c2d2453b8a7a1b3a205c53b00f212d420545058b2614128cdc00d23354b8e10092e2a707054c96e85d50b961ad29b5c06d0a454ace2c48ff70dd13e761aa87351e722d4495980a326d50b6e1a782db0509280e91b834e802f005c7d08f9d156121661ad885893d3280c4f4474386da1d0a9bcc3750ded403e2c5900e968b009c5a24fdf9fbe0baa5b4c30f062a0a82008c01116d21762980c05f26020232936d333262d280e501926ca5d3080c97453778b1613c2969c381036a0da47b192d2823f02cc08f81caa6df0c846e352e785da4b9a9a4c54d266d4cce00a800f01b5406e7aa901a96d32da400c80daa64f) (ReplayFast.packedGroup 6 0x22da1cdc5cb0b860e741cd857f0c5e2d847aa43a18ba2170c323865b0b0250a200cc3a1003221323efc4bd24c10e8645183a10dfe1f7a1d0c3a910c60e842c493d9249d218e45187df80321f7a42ec31b0871006645180188fe7162c46047398fe6002200cc3a90e7219c400c8868900b0e7c1cd8b3b038a226c0518f8c80330ea43388805005a002c00c887927f61bfc05e886f015633d424a84c3086633640718c1a90ab0d648ec48418b063d523f9c67d17411f7e43088028eaf1d5c3c041c18206028c0e043a1873e0e6c1d084d709aa435221dc58b261910e61ad8386875321042e585c3075210e4317843b26523d54408858d005a22da21cc3a9097610e221dcbaf0dde402221cc43b087237aa1d4c3a90877054c25c881887530ea43ef84950873054c40c8841073a0e6c2978df70dde21543f988ad087210ea40fc0ab19d91f7e3388153103221741d48e8102a620641ce83a1103e14bc29e88710fbe46c42918863026a1cfa1d4c67110822e747aa8e0310d60ea443c86ff10d110e62e585c3073a0e6c21c80890c615036a0688a68ff71fec01687d890bb15c442e81b51ea950fe402802d10f150ae1f98c8c8f131e243d4542980123d528d8c39d074205648d8540d805a20329c2d1e10f494dde3cf93850fa14d9601688a6a65306d42c78f54a54b161c27b48b38216063242ec5770ae6204a3f9c53d0a5e1fca40cc85d1032228e0da92a490ef3e3c382485d914621dc42e86ff116521768fa885c85bf096c16f53278dfe3ffa954c10322154a161cd83a126ed49461b481d2a26b0c2489a521786ae36f2904c38124fd476e1b182c0a1cf0e6c1d0869f21ab162427b47658d1e1d92868c3e718c1421e14983030d52482280ec39b074216242784f8f836a3dce2c88f549c1f2d647c74dbd852a0c2416042f3852a0c241b782f290c300b44304d4b9f2e1692241c153114621042418589114d054e0a985cb0b86352c3174db78b0249426a5c4bf208523061cf83a111812d4e2c186fd0b61159e0da856682a71e844208153073a0e6c466c4bf087123060db856e82a7054c45b48bda85a35d245dc35923b522a61b8901c908322a445d83ef10820f7c2e585c3073618bc6e748bb873621041ce8dc8908322a41f183fb073a21046ef48b3805a2332454c8a9108237e2454c8a907ca0e6c6e6427f86f609fa454c39d1bb907fe01981fe91030e6c1d0921690ab0e741d08520905737346ee83e718bd1dce24a8cbc8e7f16541b6873e8753162c1d48773005a1b542e885c30016006425d865b102602f43258ce701d2318a3b9c02d0daa17442e1839b086a1dcc25d93270cb6204c3258e050cf2383a3b9c02d07be1b542e885c3073a002c1cd80190976196c40980bd0c9637446f08d131c0a339c02b85dd0c0a421a1d4c02d02a620641d4839d073610ec3b984388fff0df479e4773873a376c1ef913b0ffe09146d443a9895a161c4094153805a1b542e885c30ee6054c2c085850cb6204c32584b11bdd054e01686d502a60ea43b9882b10aa153c3b985b290ab054c4088585116616ca415c15307520e7c1d085b90a9e20442c2856e8fef16049424773897e054c36a802d075220442b3c5851ea90ea62e885c300160e6c00c81b51726204433184c1017a204c32d8b5308b62e920a9c39d07360ea2016c39d0736054c01683a98ace1dcc1d48b9707c21ce23b9c773073e0e843fb882b0b5615ba415c39d108250a23fbc39f07421fae2d6856e8ee7159c1ce8de910aa0f8c39c8e028acf1fac1ce839b1bb237245c983e911663732016c15307be0e741cd8881108200b46e48dcf07e60fbc62c8dcd0ace16943d28f391e921dcc0d186c51b691dce009800b0119159e2b3802d07360e746e481531082373c1f78dcd07e631640de86d5054620ac6a5810b0ee61fdc0d18db49057006c005819f02651dce15185c30baa0e6c15486a31ba900b60a9888110820f7c00988a907ce0f8c1f28df918c222ec6de802d01462d4485687350e7a35443d287d30b4a3d241548566805b054c45483e5110221041ef83e31bf20f9c63088bb1b7a1b5400d801300160064672802d118242b48b7808d1aa235dc0ba80f50ee61e942d28567117a0a8c4154773a6ca1dcc79c8f490bce0eb2460c5d10b86114c22d865b1c0922ee009800b117522a60a9884107be0e74009800b1bbe0ffc1fd8c5b1bba22a46db88bb83460232454c153073a21046ef83fb1bba0e6c954839f09aa054c1ce88412856377a440c15311020e741cd88a91b920fac6e748a987c20fdc6ef48819082054a42ac39d073637641f08de890830f7c2e585c30c5d20be1ff932890571b542e185d50d460e7c1cd83a10b0e13dc24381030c8e3dcc98247ef8afa11743124739a4ee2e6c4598df682a7054c39c854f28191ce624181530e72154c3fb93750acd1ce639c8483105d1ce61cd83a11f5250fc41544838906054c9d787ef1082169429584bb0e7121069d787ef02a60e6c3d287351e722d4431280a30c8e439a3f7c48302a615f43f7857d0f4a1cd479c8f490c4a1a3c323879f11024c145a880a3020621548ce8840905f006c009800b00324ebc45e482b8b0e4c323f7c39d074216942d191e70a7a165445d87ef275620ba3f5c7eb21aa0e6c2d68b931ea91fae1cd8dca8907054c41587eb0972)) (q (ReplayFast.packedGroup 6 0x3362995c37f2655450610e91409f5f0d847d74d4b86f6352a8e8c30523a14096182902496ab17b45aa485986de21625a4c36d16914b2e18c92ca97070dec5c152999fd2098c8f8524386ba0dd443250cd8992151499b4a3d826a4cda432c6ff2486204a421c1b51001085e863867104c623020f9c575147a15d410b8a4b0a5e07cc4db857712b6493447c813910861e8c2e548438aea085c525855b0ab21e3428492cf144d085e2ba857712b606d4400821683e715d4421857712b628f41ad81f2908b12e4a0341f386e648020f8c6fd219907b6422886506b207b4323800903e207cc1ba834e90cb21940f781f1253121160f781f1108a4a661bf9298a74b05146be538986fe0d3a9bcc37507354d962b484970a414d4e39a93438f4a2efa99fc35116754cbe2968b74a64b4c9488c53298aa2410a7cacf9527e54c4e2ca8ff8a61b14dc35486cc9acf33046ca81771acd4b762ca853d0aea1682961c6fd17a949462c89250a567134c23d45b18a9e16c2910c429086613d2415c5812441200e401882aa54716149ff52a18922149a2d8c4bf0b614a7e06e8c68a53319c414346f585264eca14ec8c10de9054e1bb825b051606d41b2834f05360a740a980ad016600728b2c69f22c94a2e1b69388a50b003400180bc80430f3c0104f4b828a0c0c354836d1e95112632c90a284c7098c2245283827214c493a527b86fa4352823c671208d49de1b88f34a4e714c42d0524387221bda910c4bd0b6d480679e9315116d47c635786ab0bb147a62988b74a3bb0da42c8812d24f5077e1b981de82a7096c1428f6102a609c28d8c25b015a0344921519f888e4d4a89cc70126f144d6281840ca1f719c48ee50e789e64a8c27750d59e7a002c0f250cd8b061bdc1c886f8a17b19b433385d896cb00940278b65044941c6135826d069d01fe042807f0039414e04c803d0015413e79e833b207540d634f9343259140a61618be526b50e4630d86eb0c7a0e4280ec05522ed40366fa8d1701ca319a804cb3d065245f27fbc44d0cce128a319c5ed0c653cfe89086b488cb11942b7400b80163cfa7f8c00b267d3ec600592989f5f002c9504f9180164f3a7c7c00b27a53e3600592c29ee7002c9d64f6380163d8a7aac00b2565220e005888282b7002c0ad414f8016053a3e5c00b0f95352e00593b09193002c4644cf58016403266cc00b244119ae005866a8e5b002c3964c1b801647c25edc00b26252ed600592dc9707002c9974b7d801643325abc00b20a5033600580cc9183002c87d48b780162ed2453c00b16ad0cc600583309147002c5be489b80164a2a446c00b1f5d2206005928290fb002c7d8487780164802426c00b227121060059034904f002c7fb47ab80161eaa1c8c00b0721176600585d8803b002c00e48198076019420b83dd10020efa406c043229d20165c1919e9007200c62d83e318b1200e1fe83f11b911fee00594308fe742b427b47e7a0aa13c23ecca690c96298a2eac063048a42fa2e1c5c303f9173612094248b8750443a344eb806e01840c9808c890712f422386711fd24a7c5c7849f0d621acc234c0d707b910ee264854309dd10860e984f109e601042fd8469077d0e7e26d9006873b00b413942bd86920cfc15e42dd9ada315c0bb8d48854323cc1838a2882a7002c2fc9028805b002c210802a8037001c838401980164e943354013835e0b740d340118a063772005c8a30022203400988190aee4d9425c800b0906230441385950b461e94440901d0e6a1a7c08193f110f9002e29580110026206440684b90b4a1e9439a884d26ca002c2bb8019073a0e7c2e68827005a196400d8804805b0044005801310321734413880d097216943d287350aee00641ce839f11362cec00dc32924e62eea009c4eb0025002e005815280270044a06400b8016004c00d853d0fb1006e009852b0876004c295801b025e4a1200dc5c30baa3e3c35140138016004440681b51ee6004425c85a50f463cdc2cc800b101a0a8441385950fce3fe4446837b00321c1437c400b837a002c0168012801714ac005853d0ff5002e00d800b203a220434f8132805b004401687a50e6a21343f388a7251e21f487392c902061964991889a802700641ce839f002616922e5c4b90b4913ae00c8bdb1081054e0a988188543006415080c488ff0dec37c42a1802221da0e3c355038d004e254849e8023004c3f9801080270064008881306ea06dc88c88c1287e200c1ac80190b96006c009800b0baa411c12d88ad069e0bac15082371eb22d6423f90388023200c00c8011208e22b487490c7116e13aa438c36f10e12f1e1848fd696c314f41d048b786e2200c1ac8387003222b412d801b0baa2da41218739069d17461ba86fa802317442e585c30baa004400c8bc6915b0dc47be486b86123412430c7d10f16501a401c80310d6218243cc7a5280d200e451880290e30c248bc486b8dfe21aa2e6c01900161732437c79f0a5e47a2435c0191fe121a60d181970a4d218e14a8309209d204e37f8ff090230d6c89b47f787d61014645415382a649dc00c90bc8acf0de40f2419f833e3ca21d4c35722690e866a5928e87371bfc7c840198736206425c80188737006425483a90ace0e841cd88130956153c40843a18fee49841d0439b8752153c00c84a907360064254802d24c2) (ReplayFast.packedGroup 6 0x1ca46eb802700b6022c3aa871f0efe300403d8e0102fa35ec83a80c280b71ca402d8dd68117011c6d8804f028e01cc0738de701161244806414781ce379c0238db1093a4ec470c40e7808e456c6d840c39e12379a045cdb122ee3862026cbff008f1ca46eb8047048a319c026805b87ce0fe4a208de6809b01346aa87291bae011c11f8da3048a319c1218dc503de03a4675805b28621c7202dc0e3286a5122026c7291bae011c1228c670486371411f8da3054a1d3438f80e31a2e01346f3849300b501361f39422808f039c6d1808b009a319c3948dd7008e35540718d170926379c1f38051168a030c6e28b391c39039e0268c67175a03a40718ceb1a2e00fc034914e8117013402dd4291be901360268ceb00b6037c68b405b8c323e0c70c867b1bea10d43198414809b1ca46eb8bad22be368c2f5806316c6186497583770592011c6aa803501ce01347c1827d114e450c87f808b1bce0f7c21b814b1c0235ec02d814681cf10d45a1404d9a2e00d46fa80e7009a379c2118636809b35ec02987291bae2eb48af8da30bd6186497582c900c6011c6aa83c107c2051c70084370b9a01340484147a85a051a026cbad22be368c0238d550c3206a4026843720f23872073c0350e52375c5d6915f1b4618649758063008e35547f38dc5235a379c1f0915c809b1ca46eb83e10185011e02384fb009a319c2ea90f31c024554a16404da346011c30c87291bae013463380e70862106c7008de7285a01447f38dc5234e44a470e40e781ce45d470040e7809a319c02384fb0faa07bca1680e31a2e03a4a23404d808e13ec2ea843521e6380427c942c808f011c8c08da301ce013463384350ed101363948dd700663f9c6bd804d05ee1ddc39091751c020ff40bf807a85ef1ca46eb9175167238046028e1c81cf1ca46eb80472302368c2f580331fce35ec8d18c670ed20f7c2118de700b645141e3404785ee345c073804685ef039c63387291bae2eb40348f83101a38646d180ef1bea124c6f383e700a218241e594310ef5039e8aa806316c618649758377175a457c6d1803703de1ca46eb82f7053600743a483df086a37d40738d1701322fc46754749806e43fa394c74918ce5114705883b0e5236c241dc83b0046511470584e51c021d24633842f289613e4a1685271af610b46d1918122823712a25d4451c161d246339411849642ee2168da290771d246338bad1076511470547498046511470584e50e92368c8c08e011b8a13b441cc6c71c391d260118045288a382c3a48de710722ffa3a4c02309ca38041f88051078200943a48d7b285a05fc85d4749885a36c401194451c1613947008fe71b8a1d24a084bff885a36c23a4c5e9004a2ffc1538748a89335ec8298d16a88f414c6755445804613b470e94450d863802a22c4e5004546262de83bea12b3804364838f0d863872011d0951a2e008c89ece0b0d0237d433c913ca12b008c705909501c6319c2149444a30b3f2c0f450958046382c06f8ceb216219f470944158cea384a023c0e318cd008e0118d17008e37d43d980df19d5011e01180e71a2d008e011805f18ce03bc6fa87b32025008ea238da3004638042158fcd09a62eb47e84023975a511c6d180470046379a023c047082a1f3440091848047511c6d1944918ce2eb48c48db11aaa0614011804f07e24252a24c24b085e18daa23c42d1b62511c6fa87b3084e33ac0748c67048a00ec95e5447885a36c4394942981de319aa0dc5510985461e07a8b78885b2eb42168de72852319ca0d8dd71076461c70554458d0237d2a21c4910cf23862a0dd41b288637d2a0dd41b1a2e10b46f3867b093a3862a21d41b1a2e10b42498de6a83710b46f3805501ce37d42488e19283645daa20cdf5092650fe0718d16a85310b46f380e31a2e124c8d1c0ef1be9461e2168de721d719e434090eb1c31177e3a885dea1d712446fa442d80ba10b489d90eb18ce0fb41f383f11bea375c70087b319d6468c70c91770ea63f2c27191871c3943ae89d861100ba43ac6eb83e11bea506ca1454319f96012aa14d1771d0e386424a8d16a1d710b489d83df007643ac6fa83e91c0245bc83684e309ca35ec6e28e1d1aaa00bc07a817916f143ae216805d106e1ecc7098ceb21d6037c3a38d170ea245dc89ec4951c31404e0748cea885b382c2168681202637d2216ce0b0c2207d410e83df07e60fac1f283ef18ce37d46eb8e01227a00ec216919700be1d1c68b87511d0d44f670581f5043a33ac80983df07e60f941f78c671bae380401a8471085a4a149ae858b06ca13947945013a27a319c88b85df804a177c3a39012a27b445c3b7867d1c2620dc89e8dd6a84b1a04705541189da3872a06c74d0eea44f251fc527285a28fa813d02727611b263648dc4a7f7132c7e852c3a4be4b0c27387a088f706d4264847b201d1efe2ba86930f7e1e7a9f1c36927c511b61df846388da118c80f50c5804e0ff486251a787fa469a9fbc007000605ba9e9c5af0862155a947d28f1f2e47a29e7c4c9266d33661bb8cd8a2cb151c8b250358b1240d27a8c1b71ea14ece01883ac905f0fdc41745b18afe16c29d8c04f22ed455601b9154a75b150c8714bc786de2f1a21dc57f0875175621b85d48ed309043b452878b1a4fda877c65121dd2c0698a8b0085b70ddc16d4cd9a50e))) (q (q (ReplayFast.packedGroup 6 0x2f460dc81bb07260e545f48bd107b20eec00e4cf5828a41fc7f6850699d710cc0f14c67839a306e1c084f8980b0efc21d472986ca1cec0568f2901661ca2600c70923312ffe6e68df9214e37725f8c03b00ca0232390c58506ca1cec0568f2901660e043904bdb8d5239fa451c393072e228a255c64b09552e8e5ca8b99214e2e8a0f8c347068207c23f7c37f03e112ae1c9839709561fba5dac3b525112eb61c98395079e113c8f98e97076a10ca22ec393072e12c4325845d20a12e0e14a830d204121361d7884d0d1e4844a04864728763ff25bec7090f1e141a5b5cb63113120865f6882096c70e4c1cb84b111452d5e2c187030b6d2d160d98399072e15843a281da968712fc8764b39815e02d4032801c947f1acc8354a318e5a13cc2fd92889457191c7c548c9a6162306377906a916f0f3c6ee48a38c961fba44dc7010b6922361bd81f091070e641ca81390a0d206631088188bd717ac1fe91a49103162c1e584f687b7111c1b4928723ba06d42c4856f27f6173413184cd05ee120c9a8930f07b6007243ec29523b521de7f592fb0de91c261cb83990e1121961aa917c909b161c0698f4902061f4497c90f8907b0c14181891a9077132401e84d70a52026c038801c907301ac3e641df86b6077a3d5c37506ba16343d54827897a418a406c50109fa3602402c46115b91fee00e8133015a07423e5c3431ecd1d5e25e90a48c7f01743ab8f088c7b36046c484fd1b090eae31e863e843f00d402f903907564c1a0f7c055043d07b60f681ee8f5707b4432479b83da490a3bfc1ed2531085e0f682168ed307b4829429d83da0a7203fc1ed00fd1d260f690bc8e5b07b48f8439183da0e42394c1ed24f51c860f690d483e307b40f8415383da054a38fc1ed240100660f68018801707b4005471d83da1fea364c1ed1fe11b160f68fb08d0b07b47d7466b83da3e3a31ac1ed203518ce0f68f728c3f07b47aa460583da3d3a2f1c1ed1105056e0f6815a829f07b40a745dd83da1f2a2ecc1ed1a9517560f688c88b9f07b467a45cd83da19aa2e2c1ed0e5915560f68c1a8a9307b45ed44f983da2ed2273c1ed1705120e0f68b7c88cb07b45ab40cd83da033222bc1ed118111560f688b6886f07b4844443383da226a216c1ed111910560f68880879707b443e43bd83da21da1d5c1ed11450e9e0f6884c871f07b4413433183da1eaa17bc1ed0bb100760f6801c80b3016484f42ef805e461a16cc3470df10aee29f8c5e856f419c24142a58afe48ca144c4bf0cc509f62aa93fe847f1c1470a423d8992150c2924205840a40da0c0c18102fa317a11bcd19253e33b211ac4db077a17120f7c88d1f6d051e223880107a6127a084c2292501039e2c686ec818715242d9405b84ae00e41284047808e382c3948dd700b60fdc6fa83e52886379a045d41f0ef5016e0238e0b0cf238643408df5092a016ca1f8c6680b7016c0238e0b011636c42168da3018637d421990948117016c0238e0b175a19e433e86811c32384c6fa8e210c7a10cc70086c31c3a17d419886e10d0a196c239846480b7016c63387291bae011c705941f0ef61c743948dd700b6319c0238e0b0cf2038c70c8d17093a379c16c80510c0a1a0470083cb232637d427d81750aae16bc710405b8e52375c0238e0b0bba0e4c0738db100c6022c6f38605028e016c41e90bf1aaa00c40f7877b0d0219e46fa8e191686187c7c18e2119d608dc11a8d170b5e015c04b83cb09f6155c82d81a303320eac4aa91690eee042451541ef8e52375c0a380e71b62018c02d90bf1aaa00c4023879b1c15016e0a380e71b62011c705823d1b4609046e286c51c3a016c2738d54828f011c70580e71b6238040a382410d91051e7008147008e382c0458a3f22c21b220a3c0471c161ca46eb80391702368a073c08b1bce039c7f28d1681cf011c89e40c3808e5092045c04721d6382a02dc0471c161ca46eb940d200901362e7865e808f011c6d890bb009a030c02d8c670e52375c2f9803922ce379c0458e01086e051c6aa80e703460e3c04886351c3a017c30991071a2e0bbc70c40e780b6319c0458e0120fa35ec21b804d0186011c0738db0828f016c633808b1c0241f46bd8437009a030c0238db12302039e6e282f9059628c2045c0e71aaa460404540e780b6319c06180e71bea10d431b40e780b6319c06191671bce01340238db10e52375c784877b1f320e9c22a84571c263f54675408b9b8a030c15d8838809b030c3948dd707be022c70083e31bce185c02691a91b45030e02d8c67008e50446d8408b811601346d183df008e016c6338039257a17cca108db11b8a41f46bd82cb05f20a2450e408b808e36c485d805b18ce09343948dd70be645cc6f383e122ea37d202dc0471b621ca46eb805b1b8a022c1f383fd1bce38042168da30be62daa045c05b1b8a1ca46eb80471b62022c0a38d5503de368c12480c3009e20142f180e683df013c2f58804828f016c6e280471b62460485d40e7a24a384a061ce190116016c6e280471b62013c0268da32302355481390ce8117011c6d890bb011635ec02d8dc5008e36c402787291bae009c8c082491aaa05dc03d871d1f32441c70e82b72025022e02d8dc5008e36c4045804d1b4617cc12493b120323862045ce0120ea379c02390831b61016e0238db1009e) (ReplayFast.packedGroup 6 0x4d40ac87fd0e7e20223f0c4c90042111c9a687691ff91f5e04d81cb0a7a1f5a05ac0af016a00721c8c6ef07211ede2f785ed27c51e3e1ec852281371e3c0e587b701363cb43eec52f118d026e3db852b0fc2403c1da87dd02ae053400e84c90b1606d42b7809b20b51f863db8539201e41a42fd8123116a494442293c68fbb403c09190690bf606d484091f31032069a0b1c58b02c610cc1e58bb48f6f14f42c587f90f361f923c7c1cb0f6e162c29e878f1e520d943ee478f97da15d4369852b07320e5c3f085390a5e1e7c3f487f10f921e3c3ed81b3271d1ede7da924d10951e3e264811b025a15c48178433263600722b8c4c90b1606d40f1904f219610ca199c58b09921e3a16ac68f242d072e16a81cb05120ccc2b888cb051216443cd88a08f271acc3c992028e3f04bc81a92508ae30b5438f87b70ae215cc0e5833310421e6c44c871f10860b52422c47b0246494241dc4c9070210cc88c81e1093a14a2410c573036a206e40088c28f6f072c16a83330f6e206a116c289072a4234382822c9037201c2838d84900f0e4c1ca8b9f172a2e642098ba30c5222d23dbc2d50b221e6c38f82d50b2206d41cc8397095620940d9859522660cd493a81351e5a1f94a02888b0d66480c264856f0f27125c294478f8a8a13ca3b3c7671fa51c7e0e582d50666231c44e82d50a3f16443cd43338512147c462889d066621ec418451f8a3e0ccc28f871f097220842ba93768ecf15145d6471f87021d9c1ad871e8ecf1d9c36a82890e091d9e1ca822d21191b4609584648acf1c1437b451f851222840da851f1002211228fc28906ea0d6c0da858b09922fb482481cf22161edc2b788850fea040c04d8693060e0f2c8ff829105262244359920302ce0bf441d93648a0f0e641cb81b30b2a44ca08cc4d102ba046488043378b4a1e0c3d342d590160b549bc881a85ab202c3688289102e0b543fe85950acd0cce2ca8bd4865b19c47d542d59016449c84681cb102a0a2440b839509723e9c2e885170a3e3772116cb5f0a2e147c76b41cb85120e641ca822d0396205c2c9885f10162e343fe8373211a3d1409a88090a0e2dac3c7879306660cb419b8f390ece1aa416a880705fe341440d48078db61a4c7b48806971b072c40583750366217c14488170b2608b41cc839716d604d40a288090622341440d86d318021e5c35287c922f21e7c4034b6b8396202c42f8289102e164c1168b7d0da6206c37f8d051822066c5c6485f8396202c368c289102e0a762ba881b0ae21e6a0e5c22d053a3cb40e58123249a1b442c9884507260e5c44c84af0b3a1e94425878706ca497422f4789851222820e5c8c302461e2442f836503951e2614488cb0ae6164c2578393072e028c3c44845851215d42bc88be8acf1b4c2b3429d845a0a743688593108a2dac5eac1b3072e0e642ba86d322652dae92688a4908b493463388248fc70dcc27c46d18512187692688a0853b3cb4116c22d0fae0a243fa86d10aea1fe45b582890fea1b442b987ed0aea1fe41b4928707260e549128bd51ffe193434a87e105ee21143ed8be10d521f8c14e861d1dae138c7504be185121fd41cc83950a0a1e4c3b38f4b0fc61ac414e861d1dc9211614487f50da215d496987f88da30a243fa839507321b4435285051f261e9c2c985a08da31b443fc884516d71bfc3f2484585121fd42c98399072a4b4c3ed86f706f633d43f146d18da60a243fa8593108a1b442b387da908b0a243fa859307320e542838f930f4e12e42ce456787320e5c0d99132845b211409c822d0ffa04ec404837925c908b6422813b02722dac1168135104a159c44548238aea3e543cf481d9b023f4238ec39307320e5c5f18be1226508b61ad903f025a04d409c835b0276164c38e91091046162c82487b70146368c41680af003a172c1cc83950f461e3428286a5103a0c3c1164da387260e5c2b984af0f1316843c4845e8e3b1c740358393072a37242728ddc908b21145b54d85906a21ec4524d81899a1192422c3950732164c2838f930f4e211266cd287042d2dae14488170b162fb44428b6b1066165c45087b7221600f4081811b22d6224443a867119b12dae14483810e3e0d9442d488386f21c7a43dc35b06e61c7a3dec289095a20ca368c135211912ae8468f8524be1da474042898512361444a84ab113a2dac3f285351106202c5f692c310f62294183869306a618a4368884b0f7a3cbc79c905111312dae6c28d811107361444187e50aa21e846db8b6b1149220e6c284ab113a0a2444a8393072a14d44418825211a175c03c8ddd1b92316c01d916e910712ac6c2889d0b2e06c414488950a6a04e444187930e8a2db419a8b7d10ce15f44528d898dfa3e826c2c7010afe16dc2da8ff325ea12341c983951b922e5c80f4c0187320e546004d7b8916135a5ffc393072e02ac2bd845e8957150c6bd87a1114a0a2444a8bff0b0a160440584ab11312ffe6bd87a1114a0a2444a85b3095218a45ff853f0fca36146db88989b0b228c6c0c80b1f6a212a6bdc70123913556982857d223d2ffe1c9839517fd11761a9845c9a9720b45e187ec9a2f160c38185b496fb0e641ca8b7c97470e4c1ca8ba297d3157c31745d79d0212742eb4bd197a22002278c4471fa613240dd81b909e2055c1ec91f289e310b400e83bb09e1)) (q (ReplayFast.packedGroup 6 0xe4e0d58335112a0e4c1ca83b117d62f34215842517de2f9c35b867717f21bbc5fa43b183560cd444a839307622f4c20890a717fa301c33b86b718121bbc60643b18356058c1c98399072a104c20f8bd70d6e14145ef851311390cbe19781ab07260e546058bf717ba104c19a8894865f008c04d81630aee0e641d885a10f461e340d583950d361a5419a8749112a446419786a50a0a22721d8c1ab02c60cde2c9889d066a2254197c023036e16243b34023804620940d5c32f004606ac9bc883483570cbc0d5816317860cdc9bc87dc866f0cdc0d5908d1a0a1bfc0cd8e02866f06ac846813517860cbc04d81630aee06c446388070b262df2197c3750356026c0b1857703620e4c1cc83970da60cbc8998593066e2f0c2b088b909f212e419a88ab09760ec46e5433782c6026c2bb8399072e1b4c0d8832f2266164c0d58023072a20c419a88290a9a22da19ac16307260e5431484b3066e1022197c3750356008c0b1852b065e2f0c2648539105241ac35583350df20e4c1ca83cf0e920ecc75043358a560cbc011816303562f0c2648539105241ac04d86ef013e17fa197c4590a560dd4011809b02c620c479e853911560cbc37d856111721254426432f88b2058c01188310a7222ac0d583751e8a14ac04d8393072a0cbc6e483af0a0e22e2197c62109f23f241da812709e906ae04d937903561b4c0b1857703620cd438487a5065e168a19ac40b02c614f419a457189762132205c163013615dc1cc839726f206ac36981b12266164c0118335081620c42b885ff905a1ef4451457180460e4c1ca880117a215144148b97172601e45f88b328817058c04d857707320e5c36981b12266164c1aa8393072a15842b888b90b0e0cbc2d287a50f521cd479c878516a21b7420580a30c8e42a445545718ac206dc4008853248a21b22b0c1630136141e25688a2866b058c2c993790356008c04d87f10fb606dc4008b631a950cbe25c81628357058c3fc853d004620d40db8163013606ac2c988c7097216943d2878717fe206a0d5c09b02c615dc0d88399072e201c89940238046026c0b185770356141c3698806835714ac01181630b2a06ac3698335065e116446384c90a7222d42b08a3d03b5158601181630b2a026c2bb87411e6e1cd43d181c50386168c051810309524dec30e44598a5e058a0d5c1630a5e008c04d81b1072e0e640b185770b2a1e643e8845903561a3c7a488c709921c243d2852b0a7222d49a6861c88b3026c0d881630b2a15dc1cb83990ac21cf401181030ae24fc444481290a7a1fe20d5c09b02c615dc2ca8397073206c42b087450a56008c27a845906520d441aa8b45114a222409a921711263fe483f87f9118e0c5c2648fe103564a6c2918065086e17fc40c44598a5613d404d81b1072e0e640b185770b2a1e643e8802308b2191c312868d11860ebc86088b5099214b4463468d813606c40b185770b2a1c249a144598136058c2bb8595072e0e640d885610e7a0714051852b27b61c243d285a309521e643e880231fb21164312861d977e230a22cc09b02c615dc2ca8397073206c42b0873d038a1c243d285a30f321f44011845911862264346836d111e485c30e468d8046230c04d81630aee16541cb83990362158439e81c30f321f442958b45026a05ec3f681a9062e18767ad887e8047026c0b185770d1a141c5cf861d0d1a026c0b185770a0e0cbc2ca85a10f4a1cd40e1810307260e545d18b951732138c2898bab0d6e008a346c52b0b12058c29e85390f3622543f284b90c3a16243cd93811116058c04d85770e7e04d49e7461da6f222749bc81630a5e026c2bb93f3072a0e643d1878d0a0a1a9486388668ae3026c0d88399072e3552144c35d0dfe1ba20b1c28902c6232c9bc88a08a1b0dec35686fa89e3133c346445d889a193c79344218a8e072a19dc3b907761d2440e8549233e44620b1c28911420a2404d81630fea11849ba888482c70a240b188c506ea026c2be86d507260e5421088910d520cec419908d008e46d42309057110a1a4c27c845d1bca375445f83b121850cee2cb814506751086188828910b643a443a433b813615f41cb83990da606c43cb87c906aa0cec5be86b90db50cee04d857d0da606c41cc8395072e14320b1c28902c61fd42a3809b08c222147ad87d10e2a4cfc45f81cb8b0e13c20b1c28903961a4c0b141cb81364ab4144809b0afa3fac0b1c4611109027e1e784470976127a04dc09b0512205c0e5809f118a14dc30e87f4813f0a2404d88170b1606d40e5852b099215bc04f812320d2403c2fd87d702c6415c290857108420cec24b86fa8ae30a2404d8817013e41a480785fb0fae058c82b84c9039614ac83541638512026c40b8f2d013f026c14484c9039614ac3fa853f116228fc144809b013e20cc0d981cb0fea14fc4588817036a162c264856f0a5622441b68137060a058c1ad879b06ea232c3698571020604bc44282930d260d4c15887590ec20ce437a82590d4a0d3c93c852107aa3ee22b8c09b051248c440b416381361e2204fc09b0512072c3fa853f1162205c0da858b099215bc8468163000a027c2b847d78512026c230445d85121174442429d8976454204dc09b1016026c14e87d68fd34c940f147d7813612e43eb81cb0a5614e4297880f102a0f3c26491f32756) (ReplayFast.packedGroup 6 0x2abc51c8a7b04b6026c5878bbf0f463cdc0ee836d1efe2bc232cd30f09762e120eec37f069e077406390c70ce204ac14745c58caa193c17b440b8d1e171496386cc85d302dc1744399a0c2352219bd1b5269e181209ec13d151a04f436c833715860d6492a8a4a866f2c5c09ec6d9027a0cdc53d8a15072b0c6c380809486770ddc9174337827a2154557813d0db23ed419d413d866e2a2c1ca86d9066e295c1b88a15063610e425c813c866f0e5436c833715820d6492a8a48866f1a2c1ca86d9066e3e8c91e8359073212e420543378d160e5436c86f512f2288c19b86588deb1874511468b8db249341ca462384b61bd2175cf7d02570bac3458622823f0df408f812a8e170d440e2470980c205ca374d1bb26c118761ac8f6a89831c048e7433b932e4ebc5878671218e1d5c5c7806b0c4213041ee411f86ca047a0a0cfd1099a4fec1c0833a827b1b640ba8fa3027a16544e2413d8aea27142d189690f4a0d5439a8f390db61e7c42b93050d1e2994081921714e20db439f813d0282000459e440b8aea102c7b887a50b4616942ca853913ee12ec374440b8aea25347d2840a87330d642ba84b907323dc430e87a527250e6625c894d133e16541cc46f58ce24cac45645bb882216ea374c9f70aa6213219bc4b90aea1ba42ca85a30f4a3ce47ce8201066d1ba637487a50b4a14ac29c857113ed1ba679c8f9d1eb608044ee46d9856e2c5c16a87011f420adc56140238b0a1ca2000c02300011ab6011870c8b77008c3ce4507804616ea208c0230e150ade16a82b71256058c48a82b7856e1044283467789a63f422ffc6290d9d172605b848288230b5438085b105aa3fcc333866d227219dc2e485ff0e0212f42c084470d5a139c59683b908211ab68da816d0c6a300c5c584b713c917fe8938581097a36dc35680a32582191c91180410bfe4162356cdb7088e06dc2c0901f1f851a36325931c8cef0b540b186590b910a967f99127092a0a9232cd3af157518769d789fc8b93172416a45ff888e06dc2c0856f103a134c05b8fc28b931c047d089788a0f0adc4cb82d5155e4ebc5879067161201e425b84bd0ce2431c62e82fb0ead1306260854f10990ade28382b68ac3474c0da844709ae36da283d1cb05a90ade16a8aaf056e0b5455785070ac2153c16a8585155e141c587864b06fe29ec3388b0f096206d41b2825b176617248648ef521f63df4139867901ae453c77845c9a25613342414561961e192c2588b090c52431c6f794371bd9141e25f8b090c52141c2d78bed1c1a2b4c2e48e1e8a0f12fc584853f0c522c3c32590c71bf650dc6fc45058d1e1b5a27ccdd908b316bc6e643b18afa3faa16ac3b105aa11649228a7a88b30ec455740cd819a4d42224c0b921650ec616a83b1165621ec49e89a50afa11849b18ae687630ec47d182d487630ec416a891510f6112422c84b9275e14f49ba940715c21e943d484470b0e1cd479c878516a21894051864723f6121c56d83a300f218a420744598aea102c25c8860889325e425c94070f4a295c39a8f3916a24c147a486250146040c3478647233a288a215c3af0aae4f6a20fd1d71e7d1046a1e922288130d4ca0b43b185aa24fc25c8ac308122ba45b083b088133ccc18a8a4a876321ec4d342d585aa0e565bb8aae85ab0b54595893d08c22b9c1a98ac106e20c1c3498a8b26ea0d6412d89a5036a0e541a787cf05221d7415882db820648c216ac2d508121654208841f21d23cbc1d882db126e12e41ccc64b20120e5e063904685b710441d88575036a0e6416d8396883f241c20f8575082206d41b8843907320b6c538441f88220ec61d8893e882316542088359083e15d425c85a30f4a3ce47b8879f1302236c8db83991319107e2ca89a7127e15dc1cc8bb9160646dc5744411920e2a342ba859512d212e42d187a30f4a3cdc39a8ff91fd629c48db8a6488171e7c4c0440985aa23a450284b9081212e44e283591ee221e216acac30aea273c2ca891505aa12e452b85a31e5e1e8c55d8f37282e3fe41a98aa5236e2a6216ac9150b2a15d44bc84b906aa168c3d187a51e6e1cd479c8ff903863fac7a48aa502060b5454c4409929a23a42ba94070f4a3ce45f6879f13b90e56349835320a21b645928a8b0c8e02e47c542db8b2a15d425c85a30f4a3ce43d18f3706b60c241ca825b05b6031c80481dd0c8e192c19490a30db61a4c570427f844e09fa1d8c4b9149616541b894070f463cdc7fc8b0310b2089c187827f84fe031c89643998a7a50121cbc57514664b7418a87a523c22b2a1caca8d14ca0e4e2ba938525b90cde3cf8a98829f0e040db835d10261bfc5e2809d216a2d7a095c7ff03ca0524066410182563d3492081210ac602b42ee81e5068604040a7433586de0c3c21c432f8e863fe2174c58d1ebe111c32c856f09b24b12116c35922420c2422b820f24cd06ae2c084bd246503f617480fd035506c637f92d2835701b40b741638e023e8204dc25b0891008e0118163013614bc0d5889c8047008c1c0927f0136058c29e81ab0fc9026e0b1809b0b2606ac44e832f045a008a04dc32f0356026c0b1857703620e641cb91330da62292197c1ab02c60cdc04d81630aee06c41cc839722660cbc04d81630aee0e641cb81b1226616843d1878d03560e5419a889507261c74608841317f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51c41a84b92216376c6d48c5d09ca44ec1f38dca84f74004322803522de0234032911b0a5103c6043805707060c3c0f28517008e145402b9127018e4c540db8545099214ac27d815d0972080c2d28ddb1b361ea4306872305723c94822827b014601049ef80f084f703b413a90ad007609ec27b42b989363eec26a84d71b5237cc6a6805d0b8508e63f384f2810f1ee402b859908660d6418d82b909920e0c18a830f09764cdc835823925ce203c3fc81b702ba4afc101808704a618b4396480f862a0c3c18d8359224e41cc83086c5182e091c910942f20791b16839928510a50ae626484c30b0e20041a6821916ba3db415c44338992015c1c1830f06361b1421987f90ecf0f3c88d906a8d8b1ee402b83830d8a132402b830f06361d9c41a926d2602111c29180ed093a11e23b3c1b702ba200410184b903a6366c3b3824d007637b45c08dca8ecf03b462e80411b960ff474946c589921ee402b831b101e400432280b7011a0184032852282bb07940ae846488670d6489381e502ba10cc89380ed01321b1402092d68867021c12387670866026413847f9a4da4cda3dcc05706360c3c18a83830ff206d41ac84c90b162ecc82487b91e5240ec3fd8081029a4aec95f834f0e5a09a431682528f731ee47cf936a8ff33cbc02b83590b32130c2c58bb320923ca43fd887b029a1bbc1ec87f923e50ece7c583b304e5214e9cb81688c270f5c309849e909712ec3289150907b05f461948358b32130c4079301267603b20c3c29f05ed05c60b88c3318ae061c62f48338b7a443a418c23920d520b633e8ef10cf23bd233ec6750cfa3bca414c1b91f8d20968e18274904308049338f58901f19148008809a50a4c1a3fec5750ae624ea3bdcdab1bba3f946874745a09a019c3a246879fb6194231dc5750ae62afa304c29302161a1a2aac40707f632321e3c63b1c1908de2c491648463158c832420b8b3207de966870483971bbc407414d899214840378fe080af072c02b92cd0b321c1410540578396015c0a6869f2592193c32a872d1fd213c42e6414d9036015e0e58599078e015c34f92c90b12193c32a91650e5a13c42e284c910121d241eb85210a52151493684c30aa9015e2cc814d078e13240e582a309f61c149e184b90c120f7c2a283cf266e41ac3fe8de9026a08dc11c80571b661dec3088fcb046208049e68da51f6e07dc0178d56878f0f1c2cc8705018a3a0425c92d8903716645bb4819897637da40bc6170a4d2056151908d0a2e10cc6ee820d222e36743a381f68cd71634335480fa1de1cb23fac5cd0efd1ed635982f88efb15d42bb899a8c770f946f443d58be618ba1d9c03f2071072e0a684fb09920f543fa854703960f7c1e7906b266e05646f480570ef61df47cc87b5076618ea332c3b5087d18ee6f48fa10d5608e46d986110e5a1d2431d86651c350ece1ef85db076637648508f7718d2064c6ab41cb8fea151c0e58608901700ec84d47fd879e37a41ef82c920d64cdc17890931b6518262cc87fc87ab13242cc87050b120f141ea8547210214840e5815707ae182483584b909862e6c7e946098b121134227838f085a13ca1eac5990e0a0f14404860906421fc42958b9110020f52404c3670b12480c333866d100f0e3c22ec6ed225e17121e2c3670b12132435586af0dde171422e83c48c13162426485250a42439c1eb869b0d2a0e3c3a4845c878f0d9c2c484c9036e3a042b7844d0936446435586af0b8a0f161c786ec80af0f1c78483c500ae36cc3048d191f76386a3ffc497231d074e2cc81d28ffb12e499647ed8fda1ff41f290d08ffb377c1ff8c5a8fdb37246e783f318b11f5e23287688f3306e49a0463f807601140d34231846236cc4e6873f0c7d08de942806700c208da3b4c7d70162007238fc25b271102e605c920e88cf12ac382439f80ce3eda0e9c4c3097237aa0b3c3651e5102e60da858f0172111c1cf414d83a6059c0a684c91766119c2a38523079e1f720a6c157029a1fb20b3c1d30b220d940da84c917661c7c2b78f2f2092497c7c287fb07b2059c3f8832107aa14ac291876900c2341c0718c5682cf059c3c943d58b321fc41908dbb0a8a130c25c8db883a70d942c58bb30ffa119c2a3900f024641a43ee83b303a602b43a18fe123e6415c1ea87988ffb16645f687050feb3fec3f887f48ff349b4252415f82ce057c00e47f59ff64dba17ecf8305f91fc641e8921060e2b1a3f6c6591f091f763ee900e8f330d9409091630f311f96944905506651f76903906885fb0a5417e46518cae194417b47d78fae00723edd26f105e50ac74a44cf899e14923ebc84121e11e7612d879c8f7b02cc10182748f3b0d94974474382ae1d0a3ccc1d30cb302b432c479780ca4e7a3c4c08d22de45c23b3c345262a21023aac55f22451d161ec85268e87053400e4113829a044c0d446d184e209d42f691c088ab035422a411982321b421cdc375073604f207cc2bd23f20b0a026c0f923564f8c2e0804c8e5304f49bc868a8e3b1a2c37f813c8e1b33c406f8d348deb4b7c91146d98dc213d21e8c3d127f11a2e557809b027a29ec1b387ee882310443aa409b81362c5232cc0b30039026e53d809b132e15dc25c8aaf1472491433890fb13de4e84063859515e24a2c2d141dd8cb242da04dc13d095627bc2ca8369036a) (ReplayFast.packedGroup 6 0x14c425785930b3e1e9439a888b11224a0c4be8329167522463d28f391121222e2b98531095e164c2cf87a50e6a4994a0b83292506250a1cbc57310ae14c425785930b3e1e9479c87a31e6e222c7f783970959230683f8a6a917f0dd413f93669157251445589c891730f0428542fd9e66083e18a862283c708041af908504ba0dec14a81b7257e083c106845702b6446417e81e2845b0dec1af8295036a0d3c12e92bf06124bdc1168f9110e201b47eb48b5a82e25f2436c307152512b6256886c8c374e344f9441f8c36107a458c26111650b061a4833f05812276081882091070d944414899860e4ce4410488f85ae4f8489d850a879310244dd408b81160f22410c53124d10706100882103820b0a444c68f102921fe91c940515dd1cfe7f58ad086671cfc199805712090cce1998fa300ae1cfc4e184b90b2a015c39f94070f463cdc45889c31ff229ba43ac94b1fd6276a40fc89d12cd1cfe1998fa30e7e207c02b88e08e7f207c02b8901103e0ccc9af8573095a16542d187a51e72015c1998889110a4b8443a85950b461e9479c8057121623fc80b873f11de1a3c09a8315117121d62ca890b081223f240fc81f10ea015c4df48758b32015c40f888f066612bc2b993e9280e1e9479c92e110fe21d2447c51f0dfe030444748758cc221e445a89c911321b5c4d5868f062a39ec741858b025e3e6c21284c2903f015c2b983330b2a12bc2d187a31e6e3fe440f92e114d5207e19980570b2a15cc25785a30f463cdc7fc92e110ea147c37f80c1103e258243ac5950ae612bc2d187a31e6e3fe43d28f3910ea29d4455941708121b5c4b08a0d06522974347831503b604d445cc4c90b1604bc86693c8916f1b846f94255844e095245ac9c90f3e26ea459c377205522c69708332915714f4256937c914b0c2479948a3a38e1e7a450c44508e90cce199805714a922767f58a6290bf2a5c7f58976866712b402b885f008623ec52d93af0c962574a0387a51e72496c80b8a4f0d1e282418a84c90b1604bc19993c891334ebc4a2488fa70633b2445c88b111e414244ac919280a2aa2449c5390a7a239a447c355111d22464db88871285223e1a98946911727841d0895091132344443890a910b192c485487f860a26f243cc64b139121d63258a7490db15cc22885c30742221c54e486981824ad46764867860e22ca42fd3790085212e223884a8fc315143f0468d8af21a3210fc21f20f519f633f867c901f0d94407460986a218223c9c5690f2505060db814090b70d7c90c42b78daa0ada42cc58504f9215e02b872890a7105c5f8483184b62d9a2f3c5e727652056182930c8f6f00bc5bc47818aee167a0f6c3cf219a151403381ed146214823bdc6ad0f011b9e4a48feb13ad11464698887123109961b1869d0dcd086e22882648087015c529403f8436010c01f92508ed30da48f5446b8abe11aa355c9630c1b02ac53c425184a2095c01c808c8c0706d47ab40878012021c13b45d38c2e148215ec0390579145e35f8efe857b00dc15e933088e7433426144719f9a2edc139446b8f6e18ba219d1970c063efa034c7432691015e02b806908d50ece30883cc853f097c94b423b86b241041394239854e503a0c3c25b1ef23db411581870905079612d8f6d04b63de411485cd053e1da20a9c8a9045e054a0cac5752809057612d8359076504660338fb88163002410c80878c8e2d3a034c05700d20dc412d835925c2411c86386710c46035c35586af115a43a411d90372796191c3288009069e2da4003880f207101a602b8359010e44dc5e18119266601a424a80b106ea17447b492bb219a055c9778b5b069d046605880870a9a015c1ac847108660dd437f83871ed2065405bc4c9047241aa043c069010e02dc24a81192406492a08cc069016e1254901805706b24964043832300ae0e0c03480b7092a015c2e886ff016212ec1e783df010e174c0ae81e5019e046400f851708e614f440a8daa816f021c05883cf07be02dc2648545219a20c43bd45d380d21254058920324da433223ac5891fa511ce46788f5275e23e2238c3cf0ac62304988415982b2183213dc5ed26fd02de29e88f080d3021c05b806901620f7c1e784b91bb644ec6d44069a496059403440b784f602c605b8471092a124c02b808710a616642e8863709861aac35781cb0ca202c451082750fda083c8a640698ba63e0c034905c88e312e404386371bda18a4510419f8cf237c205bc05706b2021c05b819f01261664261844708e2129c377886924b111c6261844716620f5c9dd8491043209d4877865708e618d42e8419f8126400401a808f001a0184032906321ae3fd40cf938a816f021c3228c170163166431b84c3088e02dc058847508e21e6400e83d90fda2882429d3031786024a41ac3b924e1203e824865884f70f3c2a2827a810f015c1ac808724b11fe610192f28fcf13245bd87b90119028612e80a08f73018403291f28e47234c5a889188c1b480c35992a08b8725f43cf896e88670f3c293933707ab1bbc9c340f9840203e215cc6ef0a5109ee25284a10dde42e20a3c25707aa093a078c257049e17cc8054087810e1514264805706b2166407884c31fa20d34004864704e6092439c40f181e2021c2a284c900ae0c3c18d827b24da4c04076904d00d201ac29486ef208a)) (q (ReplayFast.packedGroup 6 0x14ec4ab82d7031e189c18a821d079100a6053815b032a166419982d504ba0c149e181d30f4a3ce47a4868f0c4a17843238735260a04140818b510052028c09d87a70e261cbc3d187610a62063c12f919d0d521a4429d80a500ea192416b8607109e16ea12fc5312786074c3d3872f0276063c3d28f391e9218942f08735260a04145a880290e261e8c3b080a500ea20fc35686490d521a4429d85070c0e0b5a12ed3c303a61e9479c873515fe262c5a8862514de028c3238f8b154506c6298825c832b065419982ed0e52056c05381b10fe22bbc09d85310b2612e435485a50f461e9c3b0878d0e5e223a0d8c72903621bfc0b684d4832b029c22e82ed10f60ccc394815b014e14c40ca825f210e0cb2176c0a706660bc49bc80a702b60ccc2cc82d52786074c3d3872f0f4a1cd4298859305da2ee45648ae502760c145a880e9031d167e1cd855b280913561328d7c895b1aa43df4265827604e44f341959592276c0ca8ae484bb21fc4f6415b82b62fb40ad825d09560994053845d86661a2c56888231625099612e887b02b509760ad8bed014e09944f68333014e099458785310b960ccc053815b04ba09945878ad10f4e1cbc44c432b8d2a1a6c2ec426584ba147c0ad425d8666029c0ad8265014e0972132c26506564ea409c855b0a62164c25c863b0b4a431c3d184158d4a1c62195c1d30f4a3ce43d18f370b260d6c12f92831fde0ca4063832b157e291c1dbc30f117d0cae36e88230fb2054c54b4265964e27f41c98ae084bf0cac4ed415b814e056c12f83b704ca29e413282951ea22ab2132c363210a1bfc409830916be190c3588457082a09942fc9266876f056c053833326f20bc64ca8577161e074c3d2873505e1097e0ad80a704be21ac4ca80a706662c3c8f487a50e6a15dc4f692830652070c081869f10fa0c2c51b425f82b6029c12f89950dfe3e844bb425f814e0ccc2bb825f0aee056c05383330dfe0edc0e987a50e6a3e8442f43b793fa16545dc8ae084bf2c3c0e987a50e6a1cfa0adc0a702b609762cc8b771559056e9e1837b014e0ccc09e81d30f4a0edc0db845d06ae0a54842825f12ce0e5c0f192bf04ba04c4350815b08ae21c212fc357052a0c245d8825f151111769e18333014e04f40e987a51e721cd41768feb15ca2d4431280a30c8e1f647c5885e876f4f0c19980a7027a0edc22e88a512ed117614a830906ae074c3d280a717621de455f43b7a7860ccc053813d03a61e9479c873510ea4a0c194885f076e3fac0e28ae501461b74515881e876f029c17641c19112070215fd2c90d3e190415f90711f810e9e2c4924687370db43548b70865b208c57f432b90462802178c73f13290bb64d1882312fd0bae085933c842304ec09c89e283a7164c93940a984b60dfc175871e814f0cb405380a901e73e8c52940a9865a21ec9bc832d1f46029c05485930ae614c4257859f12ba1e9439a926514b502a6199839a814f0cac19684ab065a49141089295095e215c2988e8125b6074c1ef80a70dde12547d380471b521aa484940a786660844196908d07024c540b780f31d02033c9fb80bd10ae14c4257832b03a60f7c09a9245252a15cc2c9859f0f461e3488c86a50a161624580848f1b5233840f58f0900ba029c054877a84230cb4195857310ae14c425785930b3e1e8c3c6924510ae14c41b38593036e3a0484692db019e0e9c0e9821106ce19b43778495093637ac26a858908b90846846813505920e040db91190a1a1a9417682f10a164afc2ec8211076d074e19985990aae074a1dbc3df076e424c6d38e931b310cae19584af065a166438292da879301cc12b432ba6f20cb4922832d10f615cc42b8531095e164c2cf87a51e721cd43d18761065a12b41e488b504be0ca419591d112e10f2659d932324ca0ca4195810323a2078c554425f86b242141cb825f0d421a642ec41e386b2078c1849130872f0d640f1830922190cb61cb832d137e0f2419683970ae61b5c29884af0b26167c3d287350f461e3479b928302723fbc19480c71676294c33890c70d4a142c1e09311094e113c3b48962865b0e5c2b986d70a6212bc2c9859f0f4a1cd43d1876107920d9c196861b04b60dfc33890c70dce497c7c2928d1052229a373c9490dce2cec96483290656178c8e889e28c370e5c4e6832d8ae612bc36b8397079214c42c9859f0f4e1cbc3d287350f463cdc9418fef06d60ca40638b3b065a25cc92f810310422fb443643c9872e1b5c1e489f30a62164c2b984af0b3e1e9439a926512923ce430d886397da275a1e4c5990ae64a0c1948b770b26505c5594397872e0f2437f851f1f4221a236bc3330e510f26199813d072e222c45589c910f215cc29884af0b26167c3d28f390f461d841e486dd0dae0ca4195868f23a2218c4de488b8ae614c425785930b3e1e9439a87a30f1a3cdc94181391fde0ca40638b3b111619c486386a50a160f042539311089e22441ad91ea9123505c4b6488ba82e296a1cbd379072d0bae33882eb218d0e5e1cb8bed072e06d41ac83331116096c38f8671218e04ac456488b8ae6222c4e988570a62225419a8a26911715cc42b8531095e164c2cf87a51e721e8c3b0888b271a505c194832b23a226bc19a89d4911715cc42b859325060ca4a0b439790ae0dd41cb8f3511162294311488b8ae6) (ReplayFast.packedGroup 6 0x29e02180a7018a00a436b88e31226164c5df85730f461e9479b8f3920fe243c1848d05123223ec228864b0a0a08b2062c1e3018a0d5c133805710ae178c2c9826904d6234c48c84b916ea50043d187a50d1e3cdc39a907f260a243c0818dbc84d709a406281e304ce015c2f1885706ae09ac1b7829506123cd42e587a5144e2ec44a9426b8272178c2cc816d1aea12e42ab84bb1ae509a61ba8f351359099e1ab89b911f614f452d857525ba50143d28a51052a0c245d8895c83c7031482f88fb137216541ab85990a7a04bc42182d50272040452882950612485c2fe868f0d32078c2ad84b9280e1e8c20a85d483c716542d092830f4a0ca479c86db14b5040609c853d0b3d03162c6869f0511029e2cc804314a6215c1af8057014e1c142858baf122200a422983af1bb207fc6d28201139a04e46be816d052a206425480c5069e0dac0f99282818b09ac1348488814f4b3433340438086029c54980c50c3a286a062c043149e029e8c580c512e6029c55684af14a6215c2c9852f0f021e9439a9265156618c450f40c58b32482408082ec814f462c89f8973014e2acc2bb8a5310ae4fcc3d287351e7204a45a88f4904ce1892053d2cd14a5010e062890d0086029c54b41d386b24652021c0c500861eac54e857509722434a0387a5149e1cd479c8f2f0b8618947a4835503860a745a840c58086031425c81d30666244c48a85e30ae6164c2ce87a51e722fb49bc845083a7031425c87ab03be246446988fb00ae215c2f1859323ce2194a0087a50c8e1a3c39a8723260a028c081861a818b01d42cc87ab27fa0b542c9853103be031430f857503a61e8c3d287a70f1a1cd479c872f0e2618ec0db842b03c625c230fc5310b261eac0db859912fa47a43d187a70f1a1cbc389842b03c62aa2215c5870c3e409440a84c502061a3c215856e818b166416a8a5b0aea190c4ae40439526199c02180c514a5199e48880a7155919268da91188c87074c3d287351e7218ee9828b510c4a3d2414ec10304cf028c323868f0c35095e223829c80b7095c02d916e813b3a041c08267013a3cac88c46319ffe04a407cc35f063203e2176c38124c60d847a282ec885715a42154397836e20720f1c1e3072e13747e8461f82761aa4284461b82824d6a2b3c209278910ae2c3842b09ed03160db85990ace1c14062850b0cda4fec42546079e721cd41aa8b51260a1b7405181030c8e40a22ffc4bb0fc243322f1c53d0a5e24522f0c5750aee26122ddc03520b1159e223858d06c606dc9648475250e4fec32683810bb22c02176c5670e0a4d3c176455590021a2a29dc5031bd1142e2cc89310aae380a0fdc4470b0e3f640fd900688bb13c422e4507800e000c0b944f189e215540ca44f187ea10042018c9089ab37ec63181851aa5131e6a78d4502fe30ca233ccad27820fbc64d445da7d632aa205c6b7008d0a6e9fb90608267000c09941178536045c8ab40a582160634052807687930c2414a93d70c623eb430a8bc6829f053c74040a5814a1caa1c8cff9065e45ac3a086b90eb618221a2c7070aae35d2196c5330bfd02fe05f864d0ca61fd4396869709e102fe2c680bf0cd219ac34e866f0efd0cae943858d216e3fdc33683910e920e3c9ca93fa85e319343298456807f0da42c89229007d0bb60db8e8107022d7c0628267083d04961bd8367024a1be433686670c3d0496092866d0cce1bbc1b38589100d04961bd83670df6178c2c486ed24760caa08ac115024a0072175c54721c50b6e1a9835511a90836106801c85a7119c00b42659072128a12fc34508e1081619f826123d50426102810904be47f4484425f840a24b212ec2950589081608483310212362448841c18cf6381a0d8c3670caa17bc37641959d4a3b9c1fe8cac831f0d9c32a82048213063c484818f12722504230891f032a04241ac857906ea1a4c47b8387066a0bfc49182db241906560c7893912824ebc46e418f82122154482810910aa19840c7870122b1063e42a890a82130424497416f82da4e92000c0f50001056e0da83650e3d0426496892902124ebc46b410992522404084891106ca06d438f829b11e620c43ce84828213042439088e482132444490836d06ca06d41bf871f0522056c3b08671218e1a9447991b104b60d940da879d02120a1c7b1821d0fe20b4a0adc7c9271a246c12d837f06ca06d433891b111e62ecc0848f62820b196439d40bd860201de1758fea805306545f68075014e26540ca815b066601dc03a80a7211a4fdc8cd8381262a3e340b78e8100161a2c298802906c647a43d3871314f228dc100885b058a0bfc20540a58ab61c6203bc07502b6029c1998b0f0a62099457780770b3e252a03bc5310aee50144f64075832a4c9c014c0a700522c4c053815b032a166419982d5005201d457785310aea074c3d3872f0e261e8c3c68761027606f42c982a30d520c1481285090a1614ec16b818f098e014430380770222304c3924075814e00a42cc833305aa06540ad93c303a61e9479c81b11d0242348cd93f7001602f458989950c4a3d2451b8a790c8e1a3c8ce4029832a2fb42cc833305aa06540ad80a72786074c3d287a70e6a1c4c12e802913462a245238315038100a62cc833305aa029c0ad819504ba04ec9e181d30f4e1c4c39787a30ec214c401486a9060a))) (q (q (ReplayFast.packedGroup 6 0x166403f837b0282154c86386a501e61b2c36782a9054e3562079c62701e6283a0a0ca77098618a46cd90c708d61a946b182ab0d9504862fa86a2822f164c2ca89ee81e7022407940cf822e1664067411780422114010804906d226fc03f8cd914a503ce189825481ab2b4c0a28ac6819f2ddc529409d8296045a010c04912c6008400089bf14f2297c2ca9353267d00864b185770092166400089bf14be16541a884b90b46294c3d187a51e6e1cd40e280a30b0e10840108671218e2ddc13186c905e220d2042c36d20fe0c0c0ed8b0f026a151c26484f30eca149202dc1570f1d012625c805b01e649343f18bc3047e166400080c11d020214024852f1bd50216079805b249a03042cc81210aa6130c076404981aa033c21684c309260ed40428665009206bc12483b509ea0854024405b870206dc00085870582053c7a2935502821eec9fd87e3013a0a040938bc5069e0e1402d84f5035e211c01a92c480b70b040db93fb26aa2f141c080011e8a161c3dd8281013a0d3c1c287e3024e4a540218e81019e111c0a08bc3047e164c846814f18ce14ac09085530bae07ec88c849f236a05442548f7b1f26016c3d381f30b3907ee2c98587092a07ec3a480f1244647dc2f686470972366c3ed823914861c444aa42c1a6aa294a15fc32d05330aa43654297a58a3ea20a8c6a50b0e04d40a885dd0a1246d41dd84c520ae13da130d3c30b2621bc4d1420f94f2192c53f40cd841e289a026c0cd06fa06dc92f85910b9e0da48f58261009a0d3a066c1cd170e052406685dc847f1a2c0a7813c841f14bc18184ac841706e426687ba80030a8c00080528413251492689be834b26440a289a6823b261c0a2899680ff29ac0a28a7a8003000405f923d1035000634f80bf0252000418c82c717524a6c160834305320a5c10485cd09060a2a010c8c114f5000605f81a500020d8c010812925921a7c8d782c3276a0b140d18343052e13d4976803b0905008614a830d041500065f680bf025200040d2823f00fe0d5c18b820f023a4d641a5852f027a2004010853904d62a04542896514da49941b6873284d715d42bb896c80ff02fc2978539027a01fc53b423f800206947d180bf137e0d5c18b852f0a72047409e80211381083e05f820f034901fe8b18021810a01fc9a5848300420302000cbed000108b6210813c80033e8c05f923d0efa26c453f85950b421e9479c8735054602fc0ba884912c600049328f4906da29e43478a6b061a181a107c31706ae0a54105c11526b106960d280bf062e283a0fbc041240d045614a815503c604520d2c0bf1e8e3e8c05f81f7041608dc09492c90d3e06941618507247d082e0fb852b1f4602fc2a3813d0b2607cc2d087a31e6e26ac83f8a0c83ef02fc14a815506ee283c1ab83c903c62e0c08a81a522622f942a992490fda28420f1c1bb116104860cc908c817f0a8c05380bf03ee04840438f528387011c6b985031bb5048609080bf10ae078c11681f717da0b540e193f283ef0a8c0538fa1017e082c05f82a3014e3ccc452820e824302fc15180a7005216640908f53114a07dc5d741218546029c2cc812116ee08b605f82a305fa029a090c121017d08ae4008728818b164c34540bf817e031401486610b322414442823f018a02fc01487fd03c608ac9f988e10f463cdc83f91b711fd08ae0148333120d031699380bf018a0a5415180a706ee00a41b192c90c8e002445982bf061623ca062c1e3017e4c9c5f680c50a5e00a416a80c50b2616840e1c7a31e6e070a103c66f0d5e174205fc0bf05463e8405340bf8546029c2cc8207045602fc1848704845714bc38e42078b320d843828363250e0a8c05382170b320d8438292c90c8e00243268363250e1a7c19482a3014e0dfc2c381e302da2bdc1cd84470ce2431c3dd86890c6a4e1c24f822b090611bc23b822d0262081c135804887370a8c053837f064a0e9c1a4932b04590d8699382a3014e49dc19491b706c219c4863934f236a4bf432e92fe86c346dc99383290546029c2cc8557088e431c25d9151269e46d432e43298546029c2cc80bf0e0a0a8c0538309a4ee3ccc1bf88010ce2431c1a68233050d0bb6400813c85ab15dc2b988d8853b4db43d240c586660312144c3ed1d9d09ae01c93bc84d305e441e426789be0bda116c3490532173414341e385463e8c0534145a0fe051479b87a323ce4fcc2ad859b0735070e472907f12410486966802882034f642b6400186aa16545dd92750b423e5c00040c5805224aa053c0530086272c2ca80a7149e215c2978a93018a25bc2bb93f30f461e943d48f370e6a3ce43c2907f15220c446828a9d097250049d78b51260a18943478a970146040c323935b228e0e8c54a862901d2103a062d24d014d014e05390770189000602980010385031602180a7018a273409081e30b2a15d42d087a31e6e1e945298101061a4ae44b94121939a04840f1c52f10ae294a090c5950aea16843d28f3902420d840f1830d242a1a3c80b8a530c963cbc55641e38b2a15d42d087a31e6e294c080c85720fe2a7a062c0a720ee0314080852f155d040602180c5139a2acc0539263155e25cc5ba87a31e6e41fc96a8a9e818b2acc11b80a7814e078c54c8a4f014e243406283590086272c0808a912436286a0f1c0a709f6215c52740c59526) (ReplayFast.packedGroup 6 0x12ac03f4085810a00a403f803f015203144a4928f16c21a2c25a85ff13d503161838595177200fc29e80290972501c3d187a90f4e3cdc3c2872f0e264c4c4c38973042e4b84329868b04ae0a644c940a980fe00fc04280291e5e0f6c5294085807e010c03f8085018a00fc0c381170152273208bc03f030e1a2c0a280a9007e049454f4019831e0062054c369036a02a2042c03f018a061c345852f022e01fc2c480430972479c3d187a50f4e3cdc39a8713034a049408e803f0aee4fc499f810313da021457741a591ae4cfc49441878666015c01040c5807e061c01f868b0a5e031403f8447218e19c413180431ebe06941c787c30c421e2c9fc84a90b4906963388263218e1a947af81250d1e0e3c3668bc1060628ba062c03f018a061e02b8042818b00fc34580c50085047608e8948818b01fc01f812504d501fe0c3857500fe14f492d87d10f1616840d281b5005200fc40080c483e700fc40d41a580fe0694014803f10464dd41c9899727fa25220d2c07f007e266c25c8b6080ff061c03f882310ad061e01f881b156501fe01f80438042240201fc03f0086491401f804300ae01d61ac90c70ce2014c456808700fe1c7a01fc1a500864d7c01f835b0002061c02181f3042a15d44dd859525ba14f43d194051e6e29741db8a0a807f010c9af80210002061c02185990bc207cc03a8671042a12e44dd895f0b2a4b741aa853d10ca1e9401f94050c8e1cd40818a5d0cd2095c5a892e10d92155c05183b9052d08560008a6883e7008400088fc83cb3d740234187830e06967d18042830f09840c381a50086014c03a41a583ca04f40c38075108606920f2c4b9030e14c42d287a70e5e069415181f3030e0c1c03a858f255220820d2c4b9030e01d40ba8043034a04f4863867125c21a9404f81e511260e844a241e58b2a08b41978a7483bf0c3c916921a834b061c03a80430b264a3c29885a50f463cdc3c6894502723fbc06390c70ce2111c35288b9094d061e021935f03be215c2c98187034a0a0c0f282150b461e8c79b88230b260d6c02188ed047e24941db88f88507010c1ba885d1022188a0efc18700420ccc09e802103bd0696021935f0349098637f835d23aa010a0d2c043030e4f0c0d28333042a04f42c985a30f4a1cd4130835905063dc499f893a84c30ccc09e85930546242c48282db282d06969e1804300420d6402b88570b264fcc3d187a51e6e1cd425c82a904c210244a8829d03490aa639a8593008600841ac8f71267e28040a28aff053b0c446bf814b0551061e0218053030e010c0ef813d218e19c422386a5013e0a7417f925906824d1a14ec90b120614e43df41df9046242a0c3c04300a6008200cd3a1044e0062066c25b06b23e2c13b868680a7096c1ac8375208e431c33880d7115a43bc0c3932b0d923f7c32b839c80874de40298075019a06dc17680cd0086208c0298075019a06dc176805300ea03340ef8043251e25f2115c44727f612ec1e8884a819b029c0668053053a015c09e928f0a6201d425c85a50f521e9c3c2872f0e2608ac4a88307053211244fd422ba51e25f4183889d241d033602980cd14b606d403a882304550a6603c93210c5244d419640cd80a6033425c822d90c2496a066c4b916c225f2029c29900ae0334029822d0085033614c805300863d145e1813d0c3a0332154c95b267e291a029c0530532029c02b822c80a7493414c8053014e0a7602b88230279014e14c8057027a164c053805312fa274c25c85770b461e943d487a70e6a1e14389933f0e164fc455f814f0a5e2ae431480df01d21c5c2068503057d0a6601088fa8507208c46f427f80fe1f2a135c9cd210e2a7a066c0cd143902f609d80bc84ab48dc92f423f828a23b2116c91510462462034c4d100d104561868114842b12e4084420b8a5613c20f6c587041501d60ba807483cb1ff408441db814e2a6a029c2a300a500a60ba802882a313240f6414b86fe09fa095c28303c9033e2c587e4816f151405b407f869204aa024c42508d900860248021249a033c03f800103f616540a58bbf0f4a1cd410a926503b5052e0248021249a01fc06781fb0b2a052c00089671512298c25c8150842b25b499f8a6883f725144e493af1385076e204895e82a3168c7b787a4829715dc2b9896680ff052c11681db0b2a052c0fd81510aee000410a8553216612ec051884d14d201fc385421594c2208c542414f8aa60ebc9f8870b0206028c0a791470bea0a5a0fdc1fb029608b20fdc151265e1e8c79b80010092052c0f9907f088e1e9c38987a51e721cd429685770b0e12cc314821506aa4ee45a8879f0c8e028c05381fb14b9085653493f114b6431c35282990d9d07ee33884870cd214341dc85d883e726ec41189c883b7161c0248021000226ec21089c510461e6c4e441518042493402480010412257c2ca814b04d625b4411925b12d21f443c585a10a7217fc4b2414f8aa6451c9a684cb0d45052e2c3879b0041050640084c281e7151c0d740cfa6f2008203fc4b924f900fe2ca829d0b41008602480010042033c53c89bf14be15cc2ca84af0b461e943c38f3924b629fc03f8a7b0a5e00fa03fc12324a2028c2b981b5201e0e8c450845e807f0084091800114be01244df8595019e29e425785730b461e9479c925b14fe00fc3d3871314a6)) (q (ReplayFast.packedGroup 6 0x319225cc5630b6509761af825c896b203473a44a7894e1f6c41787f6896735e463181771aa512be2a78fcc895b196c35085f709e912ae17385d48953131c2548177030a35d2254cc5f02f6310a253c7db094e0fe41f08c9e894f32441f68e98891315942d940a5814a156403b447b86ae476223bc0412221085610a89630e023e844ae427d8afe09f2237c87b046911b69ba846b814e076a230c6ff002d117e25e85810dea2d2a1edcc2121be209a171c4bd1b6e09de2238fd925661202119cc6319ce037468941618b7a0582109c5812445021e16e8c4303063512016c879138500ae1b881b90426021c24180090c8e0d340dc81b70006422c22f802b005a125401e8041169e124c91784bd262e08cc5998b41051d08ce5bf8b3302ee2e22043c34106e20e1c0dc8233010e172413b4233836a0f6c004864704260d340dc856b037606dc1b8801d005600b45a78493092a1d5c1438233002e0b8c2948047172e2e24281871c87b7308410c421388d6118418d82130c6e0f6c5d0446b86824762230c37106820e1a016c02b005a0d341a080090c8e09cc44b421386820dc41c380090c8e0d341a081b508be084c13990590431084e18d8317036e084c029808688bf0024323834d0682000c015802d169e09cc25d856c87731a343b5938c8033073c05483b9018a0bfc00c80d48773029c1dc445d97da02ba228c3070893029c15d442b84c204e411a44158cfa20b433d86811e1d103e245856e88130cf4984438f87f61db43ca838e821337e427f8dde8003000408443df800220121edc001284d0f4600089e88793000495542b380020aca1dcc001274d0ede00088ea876b000448443af800229621d3c00113a10e860008916873b0004562439b800221ca1c9c00113510e3e000854086fb0004553437b8002263a1b1c00115990d860008afc8693000457c434380022bca199c00116090cbe0008a8a865b000458f4329800227e2185c001129d0c2600089fe85fb00044ef42f1800227c2176c00112590b7e0008b1885b7000458842d580022c2a169c00114cd0b1e0008ae28583000448f42bf80022b9a15dc00115a90aa60008aea8547000449e429d8002248a14cc00111b90a5e0008940851f00044994283800229ca13fc001151d09ae00089c684c700045434261800223da12bc001145909560008a24847f000450b4235800226d2116c0011469085e0008a4c842b00044b5420d80022662105c00113390826000898283ef00044ac41f3800229120f6c001148107960008abc83c700044bd41cf80022ac20e6c001140d06960008b22832b0004457418f80022c6a0c3c00115b9056e0008ab682b3000454140f383ca03ca0abc27f1fd105562a784f4828b31a40bb8d56813302649c5412384b62ca47b0411f823e048c559800116322c3458b90c70ce23e842d785330c5237e431b8f7b236a4e8453f4123800212fc58c411f80022c6408f84bf1619047e0008b1907be048c4978079023e16bc2d687e70575048e559812314fe000458c854b1f4216b4863815906fe096c05890fb0f5e015c24780d101ae1e642b7801d0a3a020c31f88028247000425e8b18823f00048e48b18823b16147a680ae801b00342278234822b17cc95840cf80ca0f7205ac499231d0046a168011008d02be0268729016a02bc06785850a96132482d8b7b08f61f72057c0cf015d044e08985170d7e3a2c3608f1482271a3c3d686bf1e021b1c74640f39bfe045470440cf90b202d602687291e5a02d406780f3032e068c0ce858b20d213240e7905b201e2dec19e85fb20aa0efc92b8b390a4d03ce06780af809a1ca4091906920b6151c80781f7039a069c87e80af0e85033e796804d0e52153409184c9019e41aa05ac04d0e5203cc08e858b0246132482d854716f61f7408981a902ae02d208ec0f301120312079c04d0e52048c07941178de21acc50141158d7a011a07cc45d041603e40ca83f91d6103e620293dc81ab000453e40c5800228ea04ec36510821964138407f878a431a026cbed249a3ed452f924d00fe01347da81bd0412421c535407f9f4601fa026c07f1f42013403f81230aa202747da81cf20b60cf419f8a0f06ee089c1898f4105ea169c0d780b50dde087c147404da49a000456a924d009a1b545bb807e81531c1400b404d800201fc054811f009a2c62054c0a900023cb454740a9800202a40628b05210e281a062c07f02b6095486340bf80022bcc84389f0815301fc0928b76814f0004230408580020b4a03fd24d00fd005e000801680ff3ed4529404380860364454404386b20b7c874403f8c061ca2010c3672721000601f8021000202fc03f837f255e010c12d8fa10ce23eac31980f900af19c41bf92d080870d7c18681e3022a0a548988155041900fe0f9807e80530c4c00c4021808600fc02b89d700fe4d54021803f00ae275c03f8029123649140104057807e015c40d807e80af010c01f84b900ae501c3d18f3726262b1c0928a5e80af010c01f891b0042015c09280d480ff029c021c085007e02a4021807f005206dc0628555007e4a3c4b140c5822e00a2021c08500fe00fc0628043022f3d7c34a8367250e0e040db81ed1fa20ba41cb87490fae15240379386818b02a4042803f030e1a2c25c91e70f4a1cd4021924512e60d4481840a9810a) (ReplayFast.packedGroup 6 0x72c41d415b814e0b4a0acc0a705a6005c22480a702b21bfc1544159814e075422493af058e014c0ed414fa6d242aa08bc4cd110104367f5810b0321035e9fb9010819b110414480bc819310f425380bd819a035c05e80c90a19035e0668b07019a0b5425e80bd161a03240a78db701ae1cf43e986250c8e0b8c33f8b9a81af111c06682d5097a1604064814f017a2c342be8355038a028c7e1848527b219da05ec0c9029e033406b8b070af60b5437e8fff159e043429585510a86249c58480bd022e0ef453b410d819a1e8416a40d7819a1f7c16a40cd82b20a940ac833102ca05bc086818702b203240a780d706a20ec47f5810b060e15742bd81bf163a028c542835915720dc412d8f8b043209c40fa907105220ab43ac875f03661cc408b815b019a3f1422a40d782b21c040b780c9029e061c56f8b5124ca2b64051815901ae15fc0b2810d031e150c56d8139097a2cb47e184d309ce1eec0b68b8a831f05bc064814f030e2b7c9328ad916e605620b2c0d702b205bc064814f066224d4481835922721a941ba8701000205941c482ff246a14ac5b9416f82de0ea4380815882df05643808331022e043406b91c902de04f2086c15901ae239c0c380c9029e04344fd83b108f62762086c1590e0604347ff89d8821b056438180d711ce061c064814f1fd615ec4fa810d1381061e0c3833102b1061e0ac8701030e3e8455c418782b215fc2db873d0fa60564064814f1f4212f44438ab482b7035c064814f126a2c8429b8867026a04e48f289fa82b3035c14780c9029e0f7c23093750349035e260802b02b1032606b81f701ae21ec06481b506520f7c0ad8117210e2004196415b830e032406b83df02b60a3c18380170dfe06942c7853d2215061e06b830f03d9056e92680d785aa032425e80b914ed03265f680d7030e096428580d702b6035c0c7822304aa0b5443d832904b206940f6835306b6065413081170192495414742619efe056212cc46105a9088e16a864b0445095606b82d52456088e23081a4841722dc6f740d781ae07de38081f681af035c55542078992432206bc1b5040e2c1c5868a7723620d942c2873b1e52028c059820b01ae120c34280fb159e12ec2b7420ba1f629da103c6fd03ef472c59f86f90ce22aaa0ecc5510001075e25e845f21a60f6c5c741ab905600020b2c91d0d2624d20b1c1651e2e058c791416582ca1adc3618f0c82cb3c6435c8f0282c71af4785415d89520002043c2dd04d2021a0a7c9930416058c4ba411795da0d2408b8afb0e0629b48fa8aa0822f2bb41a481172396262208bc355022e4dc457a411795da06ac1a44107a8320efa068c1cf0197041c068837d0d261b5408b887b01960e9a08bc1e30afa1522083c0690741034603483a108da078c06880fd86ea10e2068c30f04a9032e1ce80a703b61a4c1a9846d03c606d40ba839b06fa421c15b80c90dbe20040f240c9826e0a4c1b683070f921f3c79b87610eba075c5a482d127460ac406580c90d4e088c0178107082101a601583ae8087005c37f837500d2045c0688359029606dc02181e301b2059438f81e101fa22a2021c14f036e4dd402181da829f06dc02183a082970bf4296830a822f00ac7a2826a80d301a406883592436095c0fb937504c1034610a82d326ea0ed2034c01700560c4410a82d3075e3d6c3e493811e6e1c742cb814b047d015e12d80568057029c926801706ea0b940a7825b00ea19c410392e123de0c6c2a3825b06b2411c02990c7005603440ae8117285e1c7c27a92bb25ce137c0348470829f005c37f839d249a078c12c82e5029e4dcc11a414f802e11ac37f80a7055e1c742cb857d275e07943498f5b0f921f3c3e88f370f061c4c38a870b029e056c31485330d960ce406f81d8867312dc28180e908190abe9c08259a49a0b9400b86ff014e0d64157871d06fa076c1e4833904b2421c0e64339a10e0c2a157c2af06f60ccc9d7842106c10abe157820905524ebc2ad42af873a0f240f182598d260d4c369830305263d6c2be87c90f9e1f443ae8715055e1c2c0fa80a304e2096419c836d074d0b9600b8375178618747a28e81211a1c7411682e50d52011c37788ad04a9156e21082c68aab1a7c9da454d80aa1d448bb44f389e6098a2a4cf890c11150617e887b04110e660ba81bd02160e620d9c36d03660ce412c920a82bf113c0af87928a7b163c34981b51b8613743dd44c5a2161c1225dc4450771119e12686368513119c25d8289098a327229cc4d7239914c612b830704c114be187921b245a0252296c1cd26ea0eda292ca190c96284a28bc517180914762a185228a2f10ec0228f3a8a1b2c349d789928a134c1c8a944758afe3f4a22ac543275a4b9c8f942df85be06dc2848475089e1154286812d19d5143616f925f0a11115616f850906d21152285c1870d260692284c2df10f602a216fc16505be14167d181e285bf48249fe80010a0a142416f83b10e6e1d7434986088a1348249fe800105be14149ba837a8a0b029c0db84f705be029c9d7820889ef200416344f38156085216fc2df08c2131a16fc2df224e03641ce44f19f9a4a6a26fc03b211d131e06a9245039d0b961728f830df5131625d83eb197112ee233828908020fa464f4289880a100c144446788ce4f0420383f11d8906266fe8dc10312)))) (q (q (q (ReplayFast.packedGroup 6 0x2f465b40f198c203c462f41e39bb237dc0fa8de883c3376470682af1bed050e17990c3178d034e06981431b9e07d46ef4143855e09546e440d1852a159c0a140a581a20e72014c0290137073c7d180a7039e014c00c82ed05e20aec05292e10135029629b8139259e0292085c10b02b1014e10680a70412078c10a8505005647d437f839303c20dec14982990602096c185837124161f243cf80531341078623083610725052e053814a8243056410440d39bb6372c1028dec816b0cfc05382c10546034c1db9087053a02d4000858702423cbc14c4121814e1e6c0de8043052d034e19f80a7016a00040db837310f60a649fd812103c23f441cb82e90776034a05ac33f076901ae03580b4824300043d5833f00020a5c090822b05323cbc1da422b837a0df2090c33f1f460e82069c2c1052e3d6c3e887150d2600040698b51076a040c051822b258a155c09084f486fb05b41b0c0a700850cfe38081aa867714448da43399a0233fc10c8c1e865f227c9ab428b91e628bc1808a2884c7331c1688c9881e30b4462c40c59982331c1308ca8817f316c0fb8c5880ff00a40158149075e08fc1b8826b06363da421c807f0086341413f407f80560c6c21c8f6905a600ac1418215210e3414197827f275e10841314029839e029c0a48017015203540628029017e01fc34540698aa6151c2a88349005601a418d823e80d301a41a485510056431c1d74069869202540268551014e00ac03491b5269e4de41ba86ef1ef6415c32e83af034a0e1c20a8739067e118c169827f0516124c349833880d315441a4802b047e0d2489b833f067a01a41138ba706760664078406986921544034404d809a1ca21a4c55106910d567568ecd043232d21a9cded05aa372a17ec2fd06a50d4665281f519650d261a480d5039e052405380a900520d4405fc0bf05750d4e62c8c61040a316a1a8c5470d150d262a880c4867337546f282051c110cc619690df22090cb683191030941052619683311f46294c50f9209211a05247a292951d021194041820304a64ca41c0855f097e1254324862e86630cb47d18331072a2822198c855065b3e8c196802b039d0cb67d183ae8197032c0ed42fd85fa373c10c8dde85fb0a2416a8dc8827f04fc5c742e38c7a0b8c73985031d110b8e27f84b485bb315c6dd817f1ad909f60ac854084cf161402691ed0e51068e21f83108287115c133413f8be2402a092c097024a1c040d191cd0249025e16e8143027e025c0928197034604ac5d08df904fa0a3c4d9427d8afe4e7487641eb929202ac4f64143824a068c0a1841d2085055620f86f8828704940d18143027e23320a1c125034610a4821413f824a065c0d1819d0c6e108c21784350972148c34580110f8e055204bc27d065a025c09f803b024a065c0d1819d1b6e426c2bf82e50b6a06fc95e83d5002104fe01d8065011d025e196827d05c604940d1813f0622025c03290df166236dc2448099094504fe13e8636812f0cb413e819703460c4417d80470d160bf41a48493012e14041688d6e812f0194047801f05f6011c3ea8d751a1e36ac671813f0286025c0f5841100b10c461888ddf1bf207dc6e7432d84fa18dc09281a3033a36dc1968331033a049413e81a31b6e0cb431b83511bf2373c0e283391bd90d460ce812504fa068c6db832d0c6e0ce41a4c349055e0b446f543499b9a04cc6e5433982ea06740d184fb067204940cb85ad27390ce65bf8b9317420e3c5ce43319c0637641688e0c865b00ec083432988fe46d2188c31104c20b446e443119bba08146e642fd9bf214046bb427d84fa0492172c57f21ed0b8e08e812485bb065c846412585ba0c44054812501a904260848d7685bb0b74015823e85bb029c18f40bd87fa02f216ac3ff01790b461fd80bc857f14fc05e42b7896e02f2158c3f901790abe1fb80bc855b0e9405e42a5880602f2148c53501790a3e29980bc85130fcc05e426987e202f2130c3ef017909661f680bc84ab0fac05e422387d202f210cc3e7017908161f280bc83ef0f8c05e41f587c202f20f6c3c30179065620380bc8313101405e4133880202f2095c6290179021643d808480eb491403a4053a48a014a08ac25b040901ee2c4819480a30dfc095402798ca009c1fe8dd30f6633a41f88de30926037468a402798ca02f4218841b084e18ac6fe81891bc6374c02890c5004e385c03d871b0ea2405484880470d061f046d781150bd63682007c00f0265072e00d9060838b0fd405e41c19e5e0002068c0d103b501de085836d026e01dc2ac839080ef0c1c2a480770d7221da072cc611bda039468841bf8e3a1a2c927813c8023004445e41b384b60d641b8834e80f301e405e41af8ac200020d2c0bd09e6030433082b3098612dc679419f84de197a05ac617016a0f720c7c1af02e2000207dc0fb01fe05760d3815c82df063c0b741958d2a43d207cc0f9088602f20c8c1310aa9063e340819e830f092c31b416f838237b2050c56909a2028400e416580ca122c23a83dc82b702f41e38dd88197032c1ce415982b2112405381db0a5e095a0acc15b02b2029c1b1836d05fa49140ed4159814e056415484610891056605381db014e056417e81b7089206f40ad835904b6005c9d78f71058e1d8c021871f06c60a448e88257057e4d1c7b68f790896) (ReplayFast.packedGroup 6 0x18b410c804f0be6125408b87531f96012c0718d1a8263012c7194117809e125431680310432045c24a80e31a65045e018862d04321bbc08b860f0f61045e0718d30822318b40188219017a013c12185f31ca638ac02587470ea24ec47698ed7092a34bc743860f0dde3b52018c04f048609342f985ed006231b463d8ca10262012a07ac04f0c5a0442018c031009e090c126862d03ee045c07a8c7f166e0684088824d0486013c2d78c84822f00c4027824d0be617b43168747009631c463781a1022e2cd42ab867509c23f4c2468c72822305042ab40f58c5a093402781f700621d443088e8700ba45dc07a811118562d1c24784d6822312542468b2f09ad03d63b98c268063013c121824d0be617b42f7862d022200c407a83a9194a320c66585e5283a40b43a38c2d0ea245dc24a8cce822330e461b8c35187a017401985e5283a1d1c60e875122ee125461f40f5809e090c12685f30be218b40ac81f7022205d4189820903fe31fc635819b0f6e03d46224209809e09342f9862d0e8e1dbc0fe85e718de114ca0d41ff8c2201743a89015213a45dc743809d09f646d40ff8495197a33440cd82cf189d07fe6138c2f03360b3c19c4159809e090c12685f30bda31b463d8ca103fa04c63a387510cea328c24a8c251d0e183c65386ef19510446018804f048609342f985db02220eb43b787770ea21c3c0fe8c6b00ba184474391771846125463941118c5a07dc0278243049a114c00084c3026207f408887470ea240540ac8c7f1896427409d809c82b3090c1268c47009e17c431685af190a507484e9177013a04ec6278495067104c6027824d0be631bc08bc5af18ed0446229804f0c5a130c0fb8243049a17cc0fe87470ea240540888c7f00ba45dc3b982ac8223013c121824d0b5e0444642909d059246d45af816c822313ec642809d80ba0eca027c243049a0e542f985f10bda18b46cd829d02220f242f287470ea20f6c31685f1072a093412185f31b36082408b81110bde0a6414e85ed079217943a38751202a013c3a687750432357c2f3809d08a601fc1ef404f991a392474a804f213a0b241c884fb236a1aa41aa41118412045c2f983951b3609342f885ef20ea04446468eab1aba0ef46c54111841241d408881170be217b42f7862d00d201e400082312549044610481170be60e5412685f1053a366c2f685ef195e32cc61d8c490bca0aac07a874b03fe1edc393813102b20442104c5f3072a09342f8829d1b36090c2f6862d072608246578675196212743224209878e0e4c05e8e591dd217943a3875127623bac24e8d351d0e183c77686ef04110f1e1c98ea7191a39242f287470ea24ec4754849d01c634a21c9c3931d4632341348e9487270e4c05e82191d850e4e64d81f71955045e2f98395049a17c414e8d9b048617b431681a1078e0e4c00083c90bca1d1c3a88116813b17cc1ca8d9b049a17c414e862d0bda0f242f2874d0eea176c04e83ac87930f2475343d39c920864728437b86f63aa21e3c4e1078e0e545cd43c78c5a01ac1268644878708c47e843bd82ee0bba073c0e709850ab66138c7f18de507464e41318afe18b404e813104860ab41e983c2855b18b4126809d077a18b404e813108a6090c2f885ef051a294c156827a8787127441c91830a3201ac28d8fe90fd2294c3a2827a877b06d42c285b300d61912098c24d072a17c42f7862d063604c413d91cb08a60ab6942843b0f9904c622980010be217b48e580c100f24f5204ec5f3072a366c31682ad08a6090c12685f10bda17bc1e4845b077a02742f280c10e8e1d4421d804d0002045e03c83da813b15fc3168395049a090c2f98d9b00961d1c3a885ed08a60f2422d83bd169e17c42f7809d250a0d9413991cb27ca047400083d5064210ec44182c9037e0a441e38c9b1d860f0c24d92ef09ae36340bb8d5e813b18b41ca824d0be617b41e4845b077a17bc2f881310f7a02740568116826318b41ca824d048617cc6cd804b0e8e1d442f684530792116c1de85ef026248cc1f04131a732477c798813110810f861f08c9b18fa07dc84e8cab0592154419043e188a602f410c8ec30aa20f7e03c800087ab0f541edcc9b22b631f21eac21906f64ec4728433f849a17c42f6862d067d0f267638219195d0f1e10c909d18f90f0e69681ef1ca10ef660c821919dd0ede62e82191bb50ec615f869311450ea6718821918e90e9686d8e128737316412c8dc8872f0ac463143958c5a0ada1c9c5f10bda487a1c8c3cd0c2231f410c8e48871f034c2d78310826f27bc09b8af0871331641578c60870f315c6dc82b11b690df61588dce86f708641588ec886e32e745c980bd01e10a6614c8ecb1966086475543619d6a3a741348c9486a71b848df435186a20d4c130828919750d4e65081951da10d466618efd04d23b6219fcc631ba208646f0430b98d23764180c2191bd10bce6668ee104323af2174c2c11976324c1688cc285830b0475981951d710b0616a80bd1df90a8e1518ca1197607dc64942a385463acc1348e9a854702f410c8ed0853b366c9f7803319190a6614c8e9f04b2325a14cc2b106a10a561448c5c82ab055437b42938826139408383dc84570d4c62e42159dd23b1c9f68d90841b317c1308c5a8413082475b8eef05623302104c2091d5e0a9464c4209838a)) (q (ReplayFast.packedGroup 6 0x3a1c7278245009e13e2035c493092201ac12284910cea334c0718d4080d7034403586751cd101ae06a80e70c164074035822121860b346a140e79e3e350435d81ef1e420b2c8618d9681ab1d4c7e5804b0cea3902068c6751d7d02762de85c1213a426404e40bb9dc60864669406b8c1640748b68d02807b18b40158027004a17cc2f885ed1cde3a3c01e82451912086473b84910cea3a4201ec6751d22124424a81a0805700ac0138f648057005c013c3950056009c2d7862d0be217b42f78def007a0f0403580bb053219d411886ef0d760d5205dc03d078200ac01385ab0b5e17bc2f8862d01761bbc252849f00be15a43f940bb848a01ac01e83c10bda17c401580270b5e084c38080250bde18b48638a531c1e09ec01a916f05f21fc408e8099065901ae01e83c10b7a18b42f88395004a00ac01385af0be6366c2e08e6b03fe09140258e430e8e184402e8751202a0f3411284fb05921ad45ed403d872a009401580270b5e36e42f685f10056009c2d782130be60e542d587010c5a00942f78b9b1bb641d40358d731a1a02ec000817d18ba091401e40bb8a96047487987cd18ba4a1406e8ce0807b41d487980650a961ed485682c30fe1009e01587010bde17b431680250be617c401e85ad097a009c12280bb01a2035407386c71bc9039e0fb86c71ba903462f8802b007a11642f685f300561c0401e80270b5a12f412280d501a2377206ac4930922122c8798065051a03ac52990af16de1bea068c62d0bde17b42f885f3004a00ac01e8027017609140688dab01aa0a5c71b40d580ba16f42e0804b0e8e1d4480a9177213a40cc04e82c9212e3c12068c6ef092a034406a941d1cc21aec73140d59a721aec69b40d19c6e1aec71c40bb848a02ec7418e231cda391433a8e8509221254739941d1a4902ee147843b0e39009e31680250be20564015803d097a16b431680250be217b42de8027174a0a8c02c81ad0002060403c8c4c80b33f3c66b40278c5a17c4012802b007a06642488675004d00f6821802b8c5a0e542f885ed0bde00ac01e805901aa1bfca048481034a0acc01f828f1dd1016601285f30bda01642c481b0807b00942f985ed0bde18b4261803d1ebe016645d80a8807b18b426185870c5a130c01580250be217b42f780d5088e121c27a83751e6a10e403f90dc8057016401580250be617c42f685ef0c5a130c073927101a206ec2b581b5117602ec01e92a481cf161c26140d1805618b40688141009a155a068c62d0056130c2f885ed24e21eec02c80250be616f445d8c2101a219c486381dd067616ec113814681a317b42f9802500b222ec1d74059805617b42f7862d0e0a03d4073402b804a0e5401580191b7100ae2f983951b3600942f885ef042a0344122802b1cfa3aac72e804b0cea1d1c77c87510dde3bec819805900ba364c83a8eca8057085437f85f3072a366c01285ed0bde18b408882c304720b4c1548359005609cc3258557069a13da088c0250be617c42f684e1244622ec15940d18be60e546cd80250be217bc31680d1179239f464381ff20ea360c1de8d5b049e0dd43ea851309c21ffc37d40d18be60e542f8829d0c5a00942f785bd01a232cc14c90751b2605f40a387d50a2601a486383a081a317cc1ca8d9b22f61d343ba85f3072a366c15382150dfe00942f885ed0bb60344325819b02222d545e783c3058d034606882a8842b17cc1ca8d9b0a5600942f885ed0bde18b42de85db1cf63a9c77b803322f61d1c3a690150eea044422982ad028e32bc1e482190faa01c483a84e9042a42040be8000855b091472d82ad09f601fc2ab42ad813a1aec1d28ec68557116c53c42978be61b1c6ce4243876e372a118c37b196108261e98c7c83ff39ac7388219190d068673b8e471c4a507469340d1804a17cc2f785bf0b7a4a6c14b8019060a0d5c0688332833700942f985ef0b7e16f434982d325360ed400c830506ae03441414199817e317c27c82191bb902fe05f80bd04d237220accdbb18ae02f46da4027804e37f2098c199003645ba088c0330759013e0278269017a3a82027cca903ee3262018c2191dad00962f6824d022200940718c62804b04440188025048609342f9804f02b2314c62a804b1e8604c20acc0e3022104c62de85c11d0e07bc30782c90e9e011a027c031004a013c3168131017a19d42488dfc8263013c01281110062090c12685f318a6315402587470ea240742488c64822f12447834111809e009408884930cea3f8a088c4930bda344a018c025009e17c42f68dd10cea12446e94025804a17c40188dc8804b17c40128031049a3162012c33f0c5a09a408885f1009e00c422c804f0bda17bc316802501ce0d7407ac36701a9009633a81110bda17c42f9804f006203d43828315004a389c37790c701950446018824d0be2326475085ed0be200c475e80310be617c471485ed0be2013c01880f5004b00942f287470ea246ca07ac2431c96090c1268c790cea393424a80e31a3d00c602782430bda18b4018821901ea395433a8e57092a038c69040f5822218b40188219009e17cc08b80f50b5e3b8c9d887531f9604c207ac031022218b410c81590ea64ec45f980f506360d220acc111006218b410c85f30bda17bc7e58159174a3b7c71680f503fa06846b04159809619d471741178062) (ReplayFast.packedGroup 6 0x6d438f82dd050205b49738bbd1f71020691b871e80ff359c03f931918a101fe0c2817f1a8d01de03c8c5680eb005403a8fb51e5e0004029800b007e1fc4190819b18ad01d600a854f1f6a002c01f83210fe2014c1b2825b1e5e11c41c340738b6e0052029c0151f6a014c039854f012501ce00a80530a9e1e747da825b0f220dfc1424053802a014c3ce8fb521f64a8c3c840538016015a025c01506ca4812021c5430029002e00a83650b0a3ca47bf8015001602cc39d400b9f6a00fc193801506ca161481d80ad036a096c1bb8287050a002c24d82f90dde135c2da403fa3960052012c637004a18ba01ec357058900a605f8c5f1bba08646e640178f9a000c888401580fe005c00a80b50002006640085ff068e022a00bc11d002b005405480150052075400b80188053005426382f08033497c03b4017802a006400a803f007a06d400b80290e3a010c3958f3705e23fbc5b681cf018e0dac5bb81430ce20da42c8811502ae0d3a021c01700521c740818043031a04e400a803f05e1010e00b80290a6e1c7201fd08d005202140ba93f72336002c740403d802a029c014817500ee026c14d908c802b005c37f803d002a029c00b80430196077c10b403d802a005c01480a70242012c02981690dfe00fc03a80ca802b029c00b80290e3a005401e80730b2e21ec0ba83d102da310c1ad8169013a162c824940b1ada442c19181030102444c32c836d050501ce014887b04d601d41d3403d807a005428f80a7002e00a438e817502720cd4298858b2216040c0c5872b01963cdc7f780c702a608fa01ec87b0a3e029c237826b1efe032a014c0a705be00a40ba803d002e1bfc0a581b5039a09f42c58fd3088a502c05183b906123cbc135403f850609fc7d9921c807b05d422882df00ee00fc0394029814e00f401f802925c24fd4065403f89f6005c2c5803f02be4a3409684c4807b05d405381d502d201cc01e801506b606d427d84c9007e162ca0580af089e113479491eb07960f6405b90cd02a203da05bc4c906ea005c15b80a5028205bc62e84eb057100f600b817503aa029c0b480730dfe012c01e80b700f20adc62e814f1a9902de26490cd0a8a41cc46490610aca02da01ec0a70242005c0ba81d502d201cc37f80af0992012c0298375098611cc1e785450d8a41cc290906107321bbc9738b7f19b602dc1c2834f09e64c4401e9002815f05d40ea80a702d201cc1ba85ff1002022e052873880e7029c057832100ee163c5c88770809b064c197401590f60054026807301c605b2039c015009a02d428f813d00e6022c29b8d7480e7022c0ac8015009a02d428f813d00e621ec09a817d07a210ac18782dc811705340ac8015009a02d403c887b01fa0c3c1e8816d01de109420c84311ade35c40458d7681df03bc6b94169860e0c141b1414d82b2005428f8bed04ae04f443d8235210e05341164015802a49342a280791086000200ac01501c705648db8335029900562648015088e163c0da856e802b056428f835b10f64934000807901c60acc330801523c6158c99b9073073e412a00ac00100e60604119935d002a05a2071c159033e493400b8073034a06840718c16834321ec1cf81a0834b056423941a180020d6c43d81b5031e12a41c1811925e1038e000815900e650cc0c08185099203dc0718cfa81ef029c05980a30a3e0d6c0da80f70ff6072403688a90ade11141ce81db077207920cfd24d02b2005c0008079079e0d6c43d9049099247cc98b8766830301cca19817f030105660ac924d035d066e25f80788303038c67e415980f2153c9518078829b0dbc11f851f042e095c3498f2f03e6192c797851f06b6053470886e904b6032a0a6d1bb0eaa382433c8e170ce2032a0a1cf8524be16441b481b50f760cac26e929c815f005c03b8705014e02bc00c832105b612c46dc84c3028635b486683d082873e1492f816d1f6e15149ae83c5029901de0148053014e0aec178834300ee047603f82ec82230d9c90986eb0b8a1a0c267410b832a02f475d40f584c63302075c2a50446071464540e78626049206cc63701ab00947bd40d1860e0ec205dcd8f0a023b92052cbe9004a18da019c061006502760b683d10689021604280a726f2029404280d9224d0216042802880d718dc012900a80cf15fc2a784e509a6138c9e4405d8faa050a02ac5f9033d012e0858052807b01840339285182d00ce2bf808d27ee150c3f3402b848a0a1a013c0bb1d7d0096013802b004a0252015c03d0c5a00ac01385f30be217b42f7804b1d7a3c7471f803322f61d1c3a880551a7e124c1798ee1048a456c733405580aa0bcc77082451cce1844743405589223c6c80e8e67048a038c666404b81a200ac013803d0bde18b42f885f300d6012c1808c6880970174068802b004e00f400b85ef0c5a17c42f9806b048a36cc6d28055009650743a3875103de40cc1648ee5087646d202ec027005617cc068867500ba1d4c7e5804b1a3a1254720405d81a200ac013803d002e12f431685ef0be217cc035867500ba125405d821f04f60aac67c405d804e17cc3168d331a3a08640258c310e8e091480a8d2300ba40cc04e8d4281a3009c015803d002e18b42f785ed0be217cc03585db1d8238a415381f90e8e19d43a88ebf01a2125469540d19d421b9421d813d03da))) (q (q (ReplayFast.packedGroup 6 0x94007807b813a016e15b801f825637b2007c0db001e00940508833038201dc1a9401381fe05aa007c013001e000406d814b092612440b2801f01e607941b880370f2d007e063856b0992505438e8291033e36ac6fe8df905aa407407887530f2e3f2c00f803903d23672009c0db0621003e06d805b0136003c00986e1024a13ba009c0db00b6003c009809b0c8e002424781250add004e06d81a300b6026c1d5865b0bea4a4c27a819d0225003e06d805b0922124c00986611066003a009c01301b601ec02d401381b6016c009814300fa0f7408a883280b703e402d810500ca0f740a6883281b7202c8de815d0bee426c0a58013022a198441991b90cb643640c7909b0006001440591bd02ba061466b83ab01f6051c06d40fb82ba3e8c7bf80fa832332fc78082891da9063e10381db240606dc1a5834123764b2c8394185a37a202c0c741479fba4462050c02510661b8430b809b013a0284277401b8036404203dc1470dc2027404d91bf00f6193c32a82f7030a02840d141858c2e02740c280bd817a03c20c2c09d044603c20a3c09d0465049604e831101431334009809d00d621440128833270e1b8437184f50332017c050803710810286125819b04e1003e3238009001e4e1c05040f3813602748bf90c88143026c04e8226801f003c01280130142033c3ea82528143026c323800900b202749ce400f8c8e0024009809b04da09bc101820103a20494245805903f2003c93580a0801f009404e80cf0faa0f740ae8147001e137418984cb0d6a03ca092c5f91f9a02741d5865b00f60bda009c0b3013a18dc0928013030a068c24990fb143d061633080b7141d004e0f38185024a027432390e10bee00240c886610cbe02dc3718641002506468de815d031e17dc0c883850dc60d7c8dc84ab063d064684d90b1237a05740c785f70c6e11c44128191016e1b8418f82e701e5004e84d8003237a05740c7801301f60c7c11b82068027004c17041e7813606140928229013a46f40ae822d031e42c42fb90e11e8a06dc0f3848f09b208bc119c1150cc108be117838506be0c7a117c409104a0b1405b831e83cf17dc1d581e71e7a097c32f422d836e124c02c81e71e7a097ca1c42298c6e02742eb81a282d7124c7e7816a830b00040928637013a04ac6308df9030a02f48de8d50824b202c04d809d045213ac092856b045a016436c8832845b202c31b809d0621049611484eb013a024c09292b701362dea114c093024a202c31b809d0352494c0328310844f0d4c8644113a70e137437781128447065416a819e817b37e405e8dce844308346fc84fd1bbd0836106819505123772088ce071bfa0654632409186be0af404892e3003903ae06387e680b7016c088404d872603ac1c9804d191e07d464e41c5843232f2083ced306c202f465140cb8c2a011a044c0c7014d01361c9825905623a5a006c143009a022404180cb00a6041c2768193001906ee926845c82cb342468782d11a21050e082804d0286022403e80cb099207940c9842d1fc206ec31081648287032c26481e5032647ca026c1430099053e30b8024809b032c063810509921ee45bd81e5009a023a0a1c0cb020a1ee48a4405b828604cc02d41438286088c0e28e9882873a940fb8ec480b7044413082d11d2900360a1814f0992032c02d9337085a00340ed421f842e00942b48612842f009406c85d2842b13240f24213804a036440b4207818e081a07dc50702e603ec0f6411182223a8c74b82551d6104460888ec3040a3b9a088c1f5055e3b3a00ac111002907fe14980148333066400a41f98fd600520f9c6e5002900ce019801483e30e3c00a406780ce00520f7c267002904fe09f801483db0b9400a41e5a23a00520efc89b002906ae0d5801483bb1f7c00a41d983b200520d7c1af0029075e0eb801482cb059400a4107820e00520edc5170029073e29c8014839b11d400a41c9895e00520e0c4b9002906c65a18014835b2d5c00a41a59b1200520d0c4f90029067e22c80148337087c00a418d83e200520c5cd1700290606446801482fb08f400a416f8eae00520b4c8270029030e061801482bf3d9400a41598b6200520abd1390029054e9d6801482a320ac00a414f887600520a6cb530029052e821801482873cec00a4141a7fe0052096d4030029048e5c780148243498400a411d97b2005208dd1c9002904563d08014820b43b400a40fda0ce005207bc663002903be7f9801481c73f0c00a40cb8a960052063c57f002902fe37e8014816f1c0c00a40b38e020052057c4bf002902b625e8014815316e400a40a78b6a0052051c5b3002902762d78014813716b400a408b8b560052042c5a9002902062c2801480ef160c00a40758b020052038d329002901b61528efc80a736dc00a405180ca10dc33b404b96960052011c54f0029002e005801506ca1614407903a80173cbc00a8fb5009600fc011800b045e0a2c18e806300da01c40288365036a0004029854f00ed014e345808105c5014600a83650b0a3ca400a800b00a201c403684c90a39014600a811b0209008e00a83650b0a3ca400a8023036a0d9438f837f0fde002c114822704b620a491b865902463fa2011c1b506ca1c7c005822700a2483c91b8fe880173ed40e080151f6a002c01f83210fe201d402983650046) (ReplayFast.packedGroup 6 0x2ee05d80d900d2020c07340bb80d2020c05d80e78a4e004434540bb813601a402981f10c7e0efc03491f30bf646d40738638814302ec76b409b80d2022204bc0d900d61bca041c069010501be050814f00dd023e27182fc8107031c0ef4059815e03da01cc0b3023500761068c611bf209a46ef400780d2001c00e8319012e18dc03e80c700d2029c0948071000e007418c8097061a069c01c81ed09921c742b58637077e16f48da80590442026a01cc2b5018e029c31b800500724f9c13a8a0e807315a42b584c90a0e175c0d18a0f09b24eda00ec0c700d2029c002800702523d1c00e8083007200d413c8a0e803b01a47a381290352018406380a7000a07b426484cb099a007404784f50d421d2410d85d918361c22047c56b0ad21364278400780d204a418b8f470352018400381ed0fc6132426691b702e5001e18b83570252001c0418039011e44c48c5870882170c1c08640eb808603aa045c08b1a1103e601181408137026c0c840f580d2014a066d0390659013602684770199026694283dd0f9a16f49e380f9013200d4198406780ce03d2050c0a10485041e66e8cdf040a339207fc06b02dd030e03b80c280cf019c12c81891bbd01be115806f071103d66ed82951bd903ce032930701c503a629d8d7c81c300ec3c440db8f2205a205ec09300ca43cc3ea8250811f132402180c716f61ee4047406d80da317200fc0230c6e01a40118093003e01e4043c12b18c1007e00f80690046024c0008637056e02b4115406f845606241be403d813a31a200fc023007a027415b8637003d00f601e815e80cf318412a8c5a807b008c01e84630c6e04ac5d0403d80d2010c03380b509ca008c049803d00de0dbc1b9832302da021a037c02300d2024c03384e3025a0e341ac866100dd00f60118fcd0086019c27284e306ae00f49df93b506960552033c4e509c601a401180bd1f9a019c193832504ba283a05ec15f175e118a033c06900ce0a846e340a1873607d41588c5a80df1494001406d9a9a060c6dc40038006005c63182591bdd000e0018de0802f000c009801706a2027478982891dc1005e00b8003054602741794041815a000200bc01301d21ecc67340138006004c1a88cbb194203640638e1302a613f40df4013813a3332001c003029e0e8c1748041174a004c00b848b09ae03ca009c08500de02842078175002501060018041072e32ba020c003056237ba00bc075015a488a001cba5017a000c00b8075015a111c020806d1fa601ac1324041815a09da00bc0bd174a010424580e1039a2e9407d8fcd092612443ea801701e2036a070c0bd029e3ae2020cdd1000602f45d28041039a2e9400b80c71de215bc15284d31df901067e68003017a126424b80410faa005c77882a51dfa138c27280db9c7634f47878e651e2235a480e8f4303f9010624c8003017a010c020806d80da3bc2020d11100820382001c0bd174a324c66185f101b60efc06380030f9a3f4c021848b0145036e5d28447268e20e409f40bd974a02f464980db197604cc65780f5199603ee24584d881eb036c3618cba81e3122c26d40db81b6145407884e501e712cc0ec40f181b6143c5d28fd081b72e9433b87d519022e947e684e518e230f406384e309a6460c665856f185207f424b87470a9a332205ecba5031202f407880db0faa03cc7e684e5018e138c269840f1aca062472d8d9b1dee07f43a387511f0103ce5d2867681b7036c28a84e5096503c605e80db031206547748ba50916136c26a40db8312065406d8ee901e21f5472f80ad1f9a38d42ef8f8081e306540c480db1dd22e94076c0c72825036e5d2867703b1032604e8150817b189c16081891d4e027475e40a1815a0762017cd530966031c0ba80a10046010c6bc81791b7e41b40df80931c0a04ec12082471b5a367c837802f230a1d4a050cd7902f637ea007c0650076003a04dc09b194e0984662409b84d2065476d409180c64452013c675004d01560188005054619d402a408b9a160814688407d81e202f416a81951b99017e07a810b1e060b5475b404f809e3b7475082d519510156083836103ee0712027c04f040a0a2464c404f998e086475d4031809e3adc0188cc0801f46240ff4005800a426c02f800f013a0adc8b7805520ea08aa02ac00500be003c8b782b721360274064806b004a18642e388330dc20a6403e87531f96036c02a80ec80fb082411883d527623232002c0b300be003c04e8647056e00149f690752186026c4194005801e027402f82b700d2000c002807d1016024c06985ed1ef62144012861908ce20cc6dc80910dc61fc487287f880fb376c0348c5d076e0a246e58ded0392138c01286191b36010c6f986011b5217a49fb82c916c9017e007809d00fa017c40582b7014235ca02fc07d001e027402f885101a5017e007809d00fa017c252806b01a5017e03e800f013a3ef402f85f90242196a02fc07d001e027402f86e310660094069405f81e6003c045805f215a059c04c807d013a034c9e5806b20ba4f4413840f3801e027415b807d1f7a03242f68f7b00d6009430c865b06aa127c3008c4704121b842b482990a52036c38e87470ea21aa411240db853a3dd46cd40a1876e31746e584e51a9a05dc0ec407d80fa0adc419800f013a185c31086470137082c2058dec80fb)) (q (ReplayFast.packedGroup 6 0x36403580ef005900360958e0d025601ec6fc400380120034007867106fe000c000809f0025000e0d880a50005004e05680c900b5003e0ea8059016a1a2c14782b70256003c00080ad00a637b40a78046801f0adc095806900a637e4701806b001e19d46fe400d91a6020c4b94009802606f40ea8059001a01d400e80190012075a00ec0a9001b00740064015856e0054676401d816604ac04b8e0c801b06f435582b7018233b405f8005003a0034010820f19e500869d7811e803b0adc00ac04d19c1004e02c804b002a004c00e82bf051e000409e8071275e047c082401d809600740008071015601a40098015037a04ac9d78df9023e0004034821f0069007600a8013003a2acc9d78aac803b00540098079003a2c4c2bd802102162b5a010c25b037a43ec7d08005254d007612d80b102560754009817500f215f406893af15a200bc7a9811302da015c338837f1aee00ac6214013802a00740108083000201e404380210052020c0008079029e01ac01287b31066004c02a809d004d00a61ac8029006e0094419914b0212092431b403785fa124c60b402181060d640de809310120084014803704061e5c0934037810606f4404835904ea09c4002904080533f34086401d810600041ac8015037a00747e6802910120432014c079056e317200ec01500de020c00082bf06b20adc0de81d50126202401080d300ca010404680050ff2074c00e90230e1900860c38108803b075404d8016802b00840d680c50042020c0008079057e047432a812d002a138c9cd8c5e802b03140108083000201e405b81bd03aa0054634808303aa006c00b401581624cd409680b7005200740428014805302c406c8036803b020c00e88092602022a010c0c506ce075405f8121014e0084913864f0caa014408a801d00d203ac0144051831a02fc03b849109161814379404d800201e415f809d19c6202462f4035856e03a41478cf1013200d4026404b815203f405681d501ea014c065804b00d603340b48051015a04ac07240cda6021274033404b888e02b423c80090095032e33890c702de048c310851308d1022e08380df011503260a780fe802b0f5c03b8fcf0029014642980f2806b00d4066400f800a37bc04e8dfa801302b40828053008e002402880ad077619dc007847d0372120c087400980a602b408280470c8e111c0ee80c9019619b423c80090cee038a065c6470ca200249fd40c9815a041402981610202033c33b806e818b02bc09040bb9f46287a028c05100dd011e07f8046815302cc0a840a1804615c2047cf8700150076047801c806f00dc0be405180d203ca007c051001d02160429190813701a4088400f882e003a048c57d038d022603493d280ff026c0d340718106003202fc0430429013e04181ae80930bec093400d818e01a405180af02ea000c06c802500d6053c94882eb15de03a435480ca800704ac063806902ea01c45d08df9051e000c0748fcf001a0072022c06902da008c00b40418a12023201bc0c71f9e054a017c4c9008605d403c82bf025603ac10b8cb8805b431c4b940178082013c024802d002e35f40ba8093006e00bc120817502b6124403293071c1a36cc6d28e1b086633b201bc175009e01240168017008a00dc3cb815a808b01146be404f802e35f4027804102ea024c12680448083012400b809b0081013e00b80bb0126092c01b80490f2e1e44048802d1bb237a46d98d19283a3692024c017013606ac00b802d1afa02a40f181e100ca41b485680459b8e05e46ab402d805a057a017c0e7048e024a016c089002e20dc01d8d7d00d2138c42984e503e6038405680eb000244447e68125009200bc09c823b0059005e00b806902be011400b815f00d201040278e0d029e0c2a027c01702be00c4295862700be013c5a68d7a80bf0b540d0404589ca00c40648000806305146be401782be00c402f8017008a3304781807f1e060a2476b8c0f01f6058a03fccc105123b5c60784930c4202b40768d3b000203741ee4045802e00c46be8045018a06541348edc808b011402f80ad01f63f34078807f032a31dc66a82ef188101fe78b8e3d05de35aa022cb4d032a305200bc03100be01fc02282bf00be330478182891dae468400b8673022d00c605083c1006204a403f84ed23e6049414880d482530284094821301d2035606a80d91e1904a60508d7d09fe084c074c0b50d1502866be80e9029e32a40bf8213016a1a2c06c80a0816b020c05a40e9829e3b5a06ec1ef250a037467b40d58a0613f46ca407d80764d12014c029008d0046008812701b2055a008c01b0d16004409380d501250126044804780d2011c093868b00ce04c401d8791056e37dc88d81c2808f031c09384d3013a1a2c5d7807d0ade04c401d80e9009212341948046824f0c44069809d02b50496345812d0279044e1088136822314540b6410da38a09d2084c3590da1039e0cb809a8177064c04d40a7817e025a014c491013a00a203ec07d18d100a623f809d010a122c2488028800702bc029809b034e020c001407d9c1a0a246f440298de60b6419b4003818e049c0538005000601f4014820d23e64444084868a80fb02bc2458491029e01f408884db0ce62e8204dc09b015e01c204dc0bb001a01a4029809b000a019486f87cd25fe0034041828f0d15) (ReplayFast.packedGroup 5 0x205240014001800e0014000400780ea02b407c800c80070014001800b11ca01a402980050016000c4f688e5037607ac007837f129201a40d290c70ce227cc35288870f921f443b08715012226c4081807f026a00247be8f7f043a278c16b82ff1cf2001a007c00300162732003c0050006002c4728303000e275a006c14b001e14ac006400f800a01a406480008017001401c80b4800b00540118005001e449c0db8015001601e406380132306004401e80668023001400783730149003e00a80430022003c005800502ea05b40598030802b00140079231002205d400a800b0952014c36280b1002e305c93681190365005e0018005001e48c400a8053031607ea00ac005224e06dc063814b231a004e063800506e600440ba856909922c02008c0c7000a004c187801f014602bc0058005061e007c0084013801e002c0028171012a008c04e82b700d9004615f807918bd003e00780b30009003e00280c7001e06dc89381cf091e01ca007c159001e05d4008811b0396005a008c03f0009003e0088159001e139404b800506ae007c18a838b024e0174022401182b2010c007c079057e3304005c00b015e03dc005c175000a03ac00580b302ae025c8da804905f600ec06d939a801705d400580eb0036024c002830f017a1f140ba809300c60914046803b024d002e0ba8059012600148f28033061e449c3c8803b09d6017c1b9921b017a0cf409380d9048a0bd2002c05902ea00140178079057e002c1c080a500fa4c7c09390df05f64462005c2b7001d001602c8003001600144a48bed13ae0c1c095802f06d205d40c080a70642044c0b68d868017000c005800512923cbc4df400b800627cc002894913da15e4005812b01a2218a005c003000a25240da8023137e2ecc1b28019139a002c38f825b06fe4abc047812f16b20804453829f0959002600189be800b00140628008800b004c3458537056e01e400780130d1614dc006817500261a2c29b80790192024c0de8809001a092c00881bd000a005413a860c802306f4006801500221832009c013005d006600180bb1361004e05780c30011003e0078c68801301640018009002627ca004c003275e00244f6805900270afc006806b01b24462004c0a100110046012861901b218dc00b8c690036035c030846704960de417a93070811002615f80c90019000e0018009010203e2004c003037600240278001015a02e44804009856e000c0dd81d5057e01e4006814f00d605bc00484fb0272004c007801b179600440448d728027005c00d8c68801f317404e8c5e801300bc39440038012000c02c82bf001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28961 : (runProg 6 (evenMask 217) (s28961,get4 s28961 0) p28961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h56 h60 h64 h80 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s28961 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4130 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z920,Z5283,Z920,Z920⟩,⟨Z1835,Z6614,Z1835,Z1835⟩,⟨Z2575,(R (R Z7472 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z177,Z4436,Z177,Z177⟩,⟨Z1190,(R Z5464 u22 22),Z1190,Z1190⟩,⟨Z1971,Z6813,Z1971,Z1971⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7712,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z455,(R (R Z4955 u22 22) u32 32),Z455,Z455⟩,⟨Z1416,Z5693,Z1416,Z1416⟩,⟨Z2199,Z7059,Z2199,Z2199⟩,⟨(R u127 Z3300 127),Z7821,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z575,Z5121,Z575,Z575⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6178,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2357 109),Z7344,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4203,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R (R Z5330 u20 20) u23 23),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1853,(R (R Z6733 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2615 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z244,(R Z4535 u32 32),Z244,Z244⟩,⟨Z1304,(R Z5522 u23 23),Z1304,Z1304⟩,⟨(R (R u103 Z2025 103) u111 111),Z6851,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨(R u106 Z2992 106),(R Z7740 u64 64),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z497,(R Z4991 u32 32),Z497,Z497⟩,⟨(R Z1462 u124 124),Z5777,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2236 u111 111),Z7098,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3359,(R Z7851 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z607,Z5160,Z607,Z607⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6326 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7407 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4280 u20 20),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5377 u20 20),Z1023,Z1023⟩,⟨Z1869,(R Z6763 u64 64),Z1869,Z1869⟩,⟨(R u113 Z2714 113),(R Z7563 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4604,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1356,(R Z5572 u23 23),Z1356,Z1356⟩,⟨Z2067,(R Z6868 u64 64),Z2067,Z2067⟩,⟨(R u60 Z3062 60),(R Z7767 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z529,Z5049,Z529,Z529⟩,⟨(R u93 Z1487 93),Z6002,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2264 u42 42),(R Z7169 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3462⟩,⟨⟨(R Z693 u16 16),(R Z5212 u22 22),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1765,Z6414,Z1765,Z1765⟩,⟨(R u113 Z2508 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4364 u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R Z5433 u22 22),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R (R Z6787 u16 16) u80 80),Z1948,Z1948⟩,⟨(R Z2784 u120 120),Z7615,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4922 u22 22),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1392,Z5619,Z1392,Z1392⟩,⟨(R u106 Z2175 106),(R (R Z6938 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3195,(R Z7790 u64 64),Z3195,Z3195⟩⟩,⟨⟨Z555,(R Z5090 u22 22),Z555,Z555⟩,⟨(R u93 Z1532 93),Z6078,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2312 45),Z7260,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3572⟩,⟨⟨(R Z771 u80 80),Z5245,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1819,(R Z6565 u64 64),Z1819,Z1819⟩,⟨(R u49 Z2527 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4143,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,(R (R (R Z5313 u20 20) u22 22) u23 23),Z924,Z924⟩,⟨Z1839,Z6639,Z1839,Z1839⟩,⟨(R u49 Z2587 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z187,Z4463,Z187,Z187⟩,⟨(R Z1197 u88 88),(R Z5479 u22 22),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1976,(R Z6838 u64 64),Z1976,Z1976⟩,⟨(R u113 Z2933 113),Z7716,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,(R Z4961 u22 22),Z465,Z465⟩,⟨Z1440,(R Z5711 u32 32),Z1440,Z1440⟩,⟨Z2212,(R (R Z7072 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3323,Z7830,Z3323,Z3323⟩⟩,⟨⟨Z585,Z5128,Z585,Z585⟩,⟨(R Z1654 u88 88),(R (R Z6234 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z7351,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4215,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z968,(R (R Z5341 u20 20) u32 32),Z968,Z968⟩,⟨Z1857,Z6743,Z1857,Z1857⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7530 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u8 Z260 8),Z4556,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1323,(R Z5530 u23 23),Z1323,Z1323⟩,⟨Z2030,(R Z6855 u64 64),Z2030,Z2030⟩,⟨(R u60 Z3009 60),Z7744,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u106 Z501 106),(R Z5003 u32 32),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u29 Z1468 29),Z5809,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2241 u111 111),Z7129,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3422⟩,⟨⟨(R Z614 u80 80),Z5185,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1735,(R (R Z6338 u16 16) u80 80),Z1735,Z1735⟩,⟨Z2472,(R (R Z7415 u16 16) u80 80),Z2472,Z2472⟩,Z3761⟩⟩,⟨⟨⟨Z87,(R (R Z4325 u22 22) u32 32),Z87,Z87⟩,⟨Z1030,(R Z5403 u20 20),Z1030,Z1030⟩,⟨(R u109 Z1905 109),Z6771,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2736 56),Z7589,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u8 Z302 8),Z4702,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1360,Z5589,Z1360,Z1360⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6874,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u60 Z3072 60),Z7772,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z539,(R Z5062 u32 32),Z539,Z539⟩,⟨(R u93 Z1493 93),Z6018,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2273,(R (R Z7191 u16 16) u80 80),Z2273,Z2273⟩,Z3489⟩,⟨⟨Z715,(R Z5220 u22 22),Z715,Z715⟩,⟨(R Z1788 u39 39),Z6502,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4380 u23 23) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1127,(R Z5441 u22 22),Z1127,Z1127⟩,⟨Z1957,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1957,Z1957⟩,⟨(R u127 Z2828 127),(R Z7629 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4931,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1400,Z5641,Z1400,Z1400⟩,⟨(R u106 Z2179 106),(R (R Z6942 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3207 u125 125),Z7798,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z559,(R Z5096 u22 22),Z559,Z559⟩,⟨(R u93 Z1536 93),Z6102,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2322 109),Z7278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5253,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,Z6574,Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R (R Z5317 u20 20) u22 22),Z928,Z928⟩,⟨Z1845,(R Z6651 u64 64),Z1845,Z1845⟩,⟨(R u49 Z2591 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z191,Z4495,Z191,Z191⟩,⟨Z1254,(R Z5509 u23 23),Z1254,Z1254⟩,⟨(R u103 Z2009 103),Z6842,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u60 Z2947 60),(R Z7729 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4968 u23 23) u32 32),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1445,(R Z5720 u32 32),Z1445,Z1445⟩,⟨Z2218,(R (R Z7076 u16 16) u80 80),Z2218,Z2218⟩,⟨Z3331,Z7834,Z3331,Z3331⟩⟩,⟨⟨(R Z591 u16 16),Z5136,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6306 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u109 Z2365 109),Z7372,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4231,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R Z5353 u20 20),Z983,Z983⟩,⟨Z1861,(R Z6747 u64 64),Z1861,Z1861⟩,⟨(R (R Z2676 u120 120) u124 124),Z7536,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z283,Z4571,Z283,Z283⟩,⟨Z1330,(R (R Z5537 u23 23) u32 32),Z1330,Z1330⟩,⟨(R u56 (R u8 Z2046 8) 56),Z6859,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u127 Z3043 127),Z7748,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u106 Z505 106),Z5015,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u29 Z1473 29),Z5966,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2249,Z7143,Z2249,Z2249⟩,Z3437⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5197 u20 20) u32 32),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1751,Z6350,Z1751,Z1751⟩,⟨(R Z2482 u111 111),(R (R Z7421 u16 16) u80 80),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4334 u22 22),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1037 u88 88),(R (R Z5419 u22 22) u23 23),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1917 109),(R Z6778 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z7597,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z342 103),(R Z4906 u22 22),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1381,(R Z5599 u32 32),Z1381,Z1381⟩,⟨(R u109 Z2122 109),Z6879,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7777,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z544,Z5071,Z544,Z544⟩,⟨(R u29 Z1506 29),Z6034,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u106 Z2281 106),(R (R Z7196 u16 16) u80 80),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3498⟩,⟨⟨(R Z721 u80 80),(R Z5230 u23 23),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z1797 103),Z6542,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2516 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4400 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),(R Z5448 u22 22),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,Z6801,Z1963,Z1963⟩,⟨(R u127 (R u103 Z2833 103) 127),Z7697,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4938 u20 20) u23 23),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1406,(R Z5657 u32 32),Z1406,Z1406⟩,⟨(R u106 Z2184 106),Z7009,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u127 Z3244 127),Z7803,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨Z563,(R Z5103 u23 23),Z563,Z563⟩,⟨(R u93 Z1581 93),Z6130,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2329,(R (R Z7298 u16 16) u80 80),Z2329,Z2329⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5263 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1827,Z6582,Z1827,Z1827⟩,⟨(R u113 Z2551 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4172,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z933,(R (R Z5325 u20 20) u22 22),Z933,Z933⟩,⟨Z1849,Z6723,Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4519 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R Z5515 u23 23),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),(R Z6847 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u106 Z2982 106),Z7735,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z491,(R Z4977 u23 23),Z491,Z491⟩,⟨Z1453,(R Z5745 u32 32),Z1453,Z1453⟩,⟨Z2229,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2229,Z2229⟩,⟨Z3341,(R Z7842 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z600,(R Z5143 u32 32),Z600,Z600⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6315 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2435,(R (R Z7398 u16 16) u80 80),Z2435,Z2435⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4256 u20 20) u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,(R (R Z5367 u20 20) u32 32),Z988,Z988⟩,⟨Z1865,Z6755,Z1865,Z1865⟩,⟨(R (R Z2680 u120 120) u124 124),Z7550,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z293,Z4599,Z293,Z293⟩,⟨Z1349,(R Z5549 u23 23),Z1349,Z1349⟩,⟨(R u56 (R u8 Z2050 8) 56),Z6863,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R u60 Z3055 60),Z7754,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z519,Z5024,Z519,Z519⟩,⟨(R u29 Z1483 29),Z5986,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2259 60),Z7156,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3455⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5208 u22 22) u23 23),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u106 Z1755 106),Z6378,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2486 u80 80) u111 111),(R (R Z7436 u16 16) u80 80),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4350 u22 22),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1042,(R (R Z5426 u22 22) u23 23),Z1042,Z1042⟩,⟨Z1940,(R (R Z6783 u16 16) u80 80),Z1940,Z1940⟩,⟨Z2780,Z7605,Z2780,Z2780⟩⟩,⟨⟨(R u103 Z346 103),Z4912,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1385,Z5608,Z1385,Z1385⟩,⟨(R u106 Z2170 106),(R Z6900 u64 64),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z3180 u64 64),Z7782,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z548,(R Z5083 u20 20),Z548,Z548⟩,⟨(R u93 Z1528 93),Z6062,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2297 45),Z7208,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3563⟩,⟨⟨(R Z746 u16 16),Z5237,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u103 Z1809 103),Z6550,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z4052⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4416 u23 23),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1146,(R (R Z5455 u22 22) u32 32),Z1146,Z1146⟩,⟨Z1967,Z6808,Z1967,Z1967⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7706,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4950 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1410,Z5667,Z1410,Z1410⟩,⟨(R u106 Z2188 106),(R Z7033 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7812,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨Z568,(R Z5109 u23 23),Z568,Z568⟩,⟨(R u93 Z1591 93),Z6146,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2337 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3642⟩,⟨⟨(R (R Z905 u20 20) u22 22),Z5272,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1831,Z6595,Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4132 u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z921,Z5298,Z921,Z921⟩,⟨Z1836,(R Z6626 u64 64),Z1836,Z1836⟩,⟨(R u49 Z2576 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z181,Z4450,Z181,Z181⟩,⟨Z1193,(R Z5468 u22 22),Z1193,Z1193⟩,⟨Z1972,Z6815,Z1972,Z1972⟩,⟨(R u113 Z2921 113),Z7713,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z459,(R Z4956 u22 22),Z459,Z459⟩,⟨(R u60 Z1417 60),Z5696,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,(R Z7067 u64 64),Z2209,Z2209⟩,⟨Z3306,(R Z7822 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z579,Z5122,Z579,Z579⟩,⟨Z1639,Z6198,Z1639,Z1639⟩,⟨(R u109 Z2358 109),Z7345,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4207,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R (R Z5334 u20 20) u23 23),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1854,Z6734,Z1854,Z1854⟩,⟨(R u113 Z2616 113),Z7515,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,(R Z4536 u32 32),Z247,Z247⟩,⟨Z1307,(R Z5523 u23 23),Z1307,Z1307⟩,⟨(R (R u103 Z2027 103) u111 111),Z6852,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨(R Z2994 u124 124),Z7741,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u106 Z498 106),Z4997,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1463 u124 124),Z5781,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2237 u111 111),(R Z7106 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3395,(R Z7852 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z611,Z5163,Z611,Z611⟩,⟨Z1712,(R (R Z6327 u16 16) u80 80),Z1712,Z1712⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7409 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4306 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,(R Z5380 u20 20),Z1024,Z1024⟩,⟨Z1870,(R (R Z6764 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u113 Z2720 113),Z7580,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z298,Z4615,Z298,Z298⟩,⟨Z1357,(R Z5575 u23 23),Z1357,Z1357⟩,⟨(R (R Z2082 u72 72) u120 120),Z6869,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u60 Z3066 60),Z7769,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z530,(R Z5057 u20 20),Z530,Z530⟩,⟨(R u93 Z1489 93),Z6006,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u106 Z2269 106),(R Z7172 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3463⟩,⟨⟨(R Z694 u16 16),(R Z5213 u22 22),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1773,Z6418,Z1773,Z1773⟩,⟨(R u113 Z2509 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4376 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R Z5434 u22 22),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R (R Z6788 u16 16) u80 80),Z1951,Z1951⟩,⟨(R Z2786 u120 120),Z7616,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4923 u23 23),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1394,Z5620,Z1394,Z1394⟩,⟨(R u106 Z2176 106),(R (R Z6939 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3199,(R Z7793 u64 64),Z3199,Z3199⟩⟩,⟨⟨Z556,(R (R Z5091 u22 22) u32 32),Z556,Z556⟩,⟨(R u93 Z1533 93),Z6082,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2314 109),Z7266,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3574⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5247 u32 32),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1820,(R Z6567 u64 64),Z1820,Z1820⟩,⟨(R u49 Z2528 49),(R (R Z7457 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4147 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z925,(R (R Z5314 u20 20) u22 22),Z925,Z925⟩,⟨Z1840,Z6643,Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4471 u32 32),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1198 u88 88),(R Z5494 u22 22),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2004 103),Z6839,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2934 113),Z7720,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z471,(R Z4964 u22 22),Z471,Z471⟩,⟨Z1441,(R Z5712 u32 32),Z1441,Z1441⟩,⟨Z2214,(R (R Z7073 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3325,(R Z7831 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z586 u16 16),Z5129,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1655 u80 80),(R Z6290 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7354,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4216,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,(R Z5342 u20 20),Z969,Z969⟩,⟨Z1858,Z6744,Z1858,Z1858⟩,⟨Z2664,Z7532,Z2664,Z2664⟩⟩,⟨⟨(R u8 Z262 8),Z4567,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1327,(R (R Z5532 u23 23) u32 32),Z1327,Z1327⟩,⟨(R u56 Z2042 56),Z6856,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z3037 127),Z7745,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z502,(R Z5006 u32 32),Z502,Z502⟩,⟨(R u29 Z1469 29),Z5855,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,(R Z7136 u64 64),Z2242,Z2242⟩,Z3432⟩,⟨⟨Z615,(R (R Z5193 u20 20) u22 22),Z615,Z615⟩,⟨(R Z1736 u42 42),(R (R Z6339 u16 16) u80 80),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2473,(R (R Z7416 u16 16) u80 80),Z2473,Z2473⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4327 u22 22) u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1031,(R Z5406 u20 20),Z1031,Z1031⟩,⟨(R u109 Z1906 109),Z6772,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2748 56),Z7592,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u8 Z305 8),Z4703,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1368,Z5592,Z1368,Z1368⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6875,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7773,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z541,Z5064,Z541,Z541⟩,⟨(R u93 Z1494 93),Z6022,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2275,(R (R Z7192 u16 16) u80 80),Z2275,Z2275⟩,Z3493⟩,⟨⟨(R Z718 u80 80),(R Z5222 u23 23),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1789,Z6534,Z1789,Z1789⟩,⟨(R u113 Z2513 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4384 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1128,(R (R Z5443 u22 22) u32 32),Z1128,Z1128⟩,⟨Z1960,Z6793,Z1960,Z1960⟩,⟨(R u103 Z2829 103),Z7689,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u8 Z366 8),Z4932,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1401,Z5645,Z1401,Z1401⟩,⟨(R u106 Z2180 106),(R (R Z6944 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3208 u125 125),Z7799,(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z560,(R Z5097 u22 22),Z560,Z560⟩,⟨Z1553,(R (R Z6110 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u109 Z2324 109),(R Z7282 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5258 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,Z6575,Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R (R Z7461 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4156,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z930,(R (R Z5318 u20 20) u22 22),Z930,Z930⟩,⟨Z1846,Z6654,Z1846,Z1846⟩,⟨(R u113 Z2602 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z192 u72 72),Z4507,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u29 Z1255 29),(R (R Z5510 u23 23) u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2010 103),Z6843,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u60 Z2959 60),Z7730,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z486,(R Z4970 u23 23),Z486,Z486⟩,⟨Z1447,(R Z5723 u32 32),Z1447,Z1447⟩,⟨Z2223,(R (R Z7077 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3333,(R Z7836 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z593,(R Z5138 u32 32),Z593,Z593⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6310 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2383 45),Z7374,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4235,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z984,(R Z5357 u20 20),Z984,Z984⟩,⟨Z1862,(R (R Z6749 u16 16) u80 80),Z1862,Z1862⟩,⟨(R Z2677 u120 120),(R Z7538 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z290,Z4572,Z290,Z290⟩,⟨Z1343,(R (R Z5540 u23 23) u32 32),Z1343,Z1343⟩,⟨(R u56 Z2047 56),Z6860,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u127 Z3044 127),Z7749,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z506,Z5016,Z506,Z506⟩,⟨(R u29 Z1475 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2250 60),(R Z7144 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3451⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5202 u20 20),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u106 Z1752 106),Z6362,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2483 u80 80) u111 111),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4335 u22 22),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1038 u88 88),(R (R (R Z5420 u22 22) u23 23) u32 32),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1924,(R (R Z6779 u16 16) u80 80),Z1924,Z1924⟩,⟨Z2777,Z7598,Z2777,Z2777⟩⟩,⟨⟨Z343,(R Z4907 u23 23),Z343,Z343⟩,⟨Z1382,(R Z5602 u32 32),Z1382,Z1382⟩,⟨(R u106 Z2164 106),(R Z6880 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7778,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z545,(R (R Z5074 u20 20) u23 23),Z545,Z545⟩,⟨(R u29 Z1507 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u106 Z2283 106),(R (R Z7197 u16 16) u80 80),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3500⟩,⟨⟨Z722,(R Z5233 u23 23),Z722,Z722⟩,⟨(R u103 Z1798 103),Z6543,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2517 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3879⟩⟩,⟨⟨⟨Z141,(R Z4401 u23 23),Z141,Z141⟩,⟨(R Z1143 u88 88),(R Z5449 u22 22),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1964,Z6802,Z1964,Z1964⟩,⟨(R u56 Z2841 56),Z7698,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z406,(R (R Z4941 u20 20) u32 32),Z406,Z406⟩,⟨Z1407,(R Z5658 u32 32),Z1407,Z1407⟩,⟨(R u106 Z2185 106),Z7011,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7804,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨Z564,(R (R Z5104 u23 23) u32 32),Z564,Z564⟩,⟨(R u93 Z1582 93),Z6134,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2331 45),(R (R Z7299 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3637⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5266 u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1828,Z6586,Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4183,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R Z5327 u20 20) u23 23),Z934,Z934⟩,⟨Z1850,(R Z6730 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4520 u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),(R Z5516 u23 23),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),Z6848,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u106 Z2989 106),Z7736,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4980 u32 32),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1456,Z5756,Z1456,Z1456⟩,⟨Z2230,Z7086,Z2230,Z2230⟩,⟨Z3351,(R Z7845 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z601,(R Z5146 u32 32),Z601,Z601⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6318 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2446,(R (R Z7403 u16 16) u80 80),Z2446,Z2446⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4272 u20 20) u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z5368 u20 20) u32 32),Z1017,Z1017⟩,⟨Z1866,Z6756,Z1866,Z1866⟩,⟨Z2681,Z7552,Z2681,Z2681⟩⟩,⟨⟨(R Z294 u72 72),Z4600,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1353,(R Z5553 u23 23),Z1353,Z1353⟩,⟨(R u103 Z2057 103),Z6864,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u60 Z3056 60),(R Z7758 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z522,Z5027,Z522,Z522⟩,⟨(R u93 Z1484 93),Z5990,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2260,(R Z7157 u64 64),Z2260,Z2260⟩,Z3456⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5209 u22 22),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u106 Z1756 106),Z6382,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2505 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4351 u22 22),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R (R Z5429 u22 22) u23 23),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,(R (R Z6784 u16 16) u80 80),Z1943,Z1943⟩,⟨(R Z2781 u120 120),Z7607,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4915,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1388,Z5611,Z1388,Z1388⟩,⟨(R u106 Z2171 106),(R (R Z6902 u16 16) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3181 u64 64),Z7785,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z550,(R Z5086 u20 20),Z550,Z550⟩,⟨(R u93 Z1529 93),Z6066,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2298 45),Z7240,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3564⟩,⟨⟨(R Z747 u16 16),Z5238,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u103 Z1810 103),Z6554,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2522,(R (R Z7453 u16 16) u80 80),Z2522,Z2522⟩,Z4055⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4427 u32 32),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1147 u88 88),(R (R Z5458 u22 22) u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,Z6809,Z1968,Z1968⟩,⟨(R u56 (R u24 Z2850 24) 56),Z7707,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4952 u22 22) u23 23),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,Z5670,Z1411,Z1411⟩,⟨Z2189,(R (R Z7038 u16 16) u80 80),Z2189,Z2189⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7815,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z569,(R Z5110 u23 23),Z569,Z569⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6150,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2338 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3644⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z5275,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1832,(R Z6599 u64 64),Z1832,Z1832⟩,⟨(R u113 Z2556 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4136 u23 23),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z5301,Z922,Z922⟩,⟨Z1837,Z6630,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z4451,Z182,Z182⟩,⟨(R Z1195 u88 88),(R Z5471 u22 22),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1974,(R Z6817 u64 64),Z1974,Z1974⟩,⟨(R u113 Z2927 113),Z7714,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z460,(R Z4957 u22 22),Z460,Z460⟩,⟨(R u60 Z1423 60),Z5700,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2210,(R (R Z7068 u16 16) u80 80),Z2210,Z2210⟩,⟨(R (R Z3316 u120 120) u124 124),Z7828,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z580,Z5125,Z580,Z580⟩,⟨Z1645,Z6202,Z1645,Z1645⟩,⟨(R u109 Z2359 109),Z7346,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4211 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z960 u20 20),(R (R Z5335 u20 20) u23 23),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1855,Z6739,Z1855,Z1855⟩,⟨(R u113 Z2617 113),(R Z7521 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z249 8),(R Z4547 u32 32),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1321,(R Z5526 u23 23),Z1321,Z1321⟩,⟨(R (R u103 Z2028 103) u111 111),Z6853,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2999,Z7742,Z2999,Z2999⟩⟩,⟨⟨Z499,Z5000,Z499,Z499⟩,⟨(R Z1464 u124 124),Z5802,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2238 u111 111),Z7121,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3412⟩,⟨⟨(R Z612 u80 80),Z5178,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1725,(R (R Z6330 u16 16) u80 80),Z1725,Z1725⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4314 u22 22) u23 23),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R Z5385 u20 20),Z1025,Z1025⟩,⟨Z1871,Z6766,Z1871,Z1871⟩,⟨(R Z2731 u125 125),Z7581,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z299 u72 72),Z4675,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1358,(R Z5579 u23 23),Z1358,Z1358⟩,⟨Z2083,Z6872,Z2083,Z2083⟩,⟨(R u60 Z3067 60),Z7770,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z531,(R Z5058 u22 22),Z531,Z531⟩,⟨(R u93 Z1490 93),Z6010,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u106 Z2270 106),(R (R Z7173 u16 16) u80 80),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3467⟩,⟨⟨(R Z695 u16 16),(R Z5216 u22 22),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1786 u39 39),Z6426,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2510 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4378 u23 23) u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),(R Z5437 u22 22),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1953,(R (R Z6789 u16 16) u80 80),Z1953,Z1953⟩,⟨(R (R (R Z2813 u23 23) u39 39) u63 63),Z7618,(R (R (R Z2813 u23 23) u39 39) u63 63),(R (R (R Z2813 u23 23) u39 39) u63 63)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4926 u32 32),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1395,Z5623,Z1395,Z1395⟩,⟨(R u106 Z2177 106),(R (R Z6940 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3205 u125 125),(R Z7796 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨Z557,(R Z5092 u22 22),Z557,Z557⟩,⟨(R u93 Z1534 93),Z6086,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2315 109),Z7267,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3575⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5248,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1821,Z6570,Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z4079 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4148 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R Z5315 u20 20) u22 22),Z926,Z926⟩,⟨Z1843,Z6647,Z1843,Z1843⟩,⟨(R u49 Z2589 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4472 u32 32),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1199 u88 88),(R Z5497 u22 22),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2006 103),Z6840,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2942 u125 125),Z7721,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z476,(R Z4966 u23 23),Z476,Z476⟩,⟨Z1442,(R Z5715 u32 32),Z1442,Z1442⟩,⟨Z2215,(R (R Z7074 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3327,(R Z7832 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R Z588 u16 16),Z5132,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6291 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u109 Z2363 109),Z7362,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4219,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,(R Z5347 u20 20),Z970,Z970⟩,⟨Z1859,Z6745,Z1859,Z1859⟩,⟨Z2670,Z7534,Z2670,Z2670⟩⟩,⟨⟨Z281,Z4568,Z281,Z281⟩,⟨Z1328,(R (R Z5533 u23 23) u32 32),Z1328,Z1328⟩,⟨(R u56 Z2044 56),Z6857,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3038 127),Z7746,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z5007 u32 32),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1471 29),Z5954,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2247,Z7137,Z2247,Z2247⟩,Z3433⟩,⟨⟨(R Z616 u80 80),(R (R Z5194 u20 20) u23 23),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1737 u42 42),(R (R Z6342 u16 16) u80 80),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2475,(R (R Z7418 u16 16) u80 80),Z2475,Z2475⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4328 u22 22) u32 32),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1035,(R Z5410 u20 20),Z1035,Z1035⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6774,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,Z7593,Z2768,Z2768⟩⟩,⟨⟨Z340,Z4704,Z340,Z340⟩,⟨Z1369,Z5593,Z1369,Z1369⟩,⟨(R u109 (R u106 Z2116 106) 109),(R Z6877 u64 64),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7774,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z542,Z5067,Z542,Z542⟩,⟨(R u93 Z1496 93),(R Z6026 u64 64),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2277,(R (R Z7194 u16 16) u80 80),Z2277,Z2277⟩,Z3495⟩,⟨⟨(R Z719 u80 80),(R (R Z5224 u23 23) u32 32),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1791 u39 39),Z6535,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2514 113),(R (R Z7446 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4387 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1139,(R Z5444 u22 22),Z1139,Z1139⟩,⟨Z1961,Z6797,Z1961,Z1961⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7690,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4935,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1402,(R Z5653 u32 32),Z1402,Z1402⟩,⟨(R u106 Z2182 106),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3209 u125 125),Z7801,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z561,(R Z5100 u22 22),Z561,Z561⟩,⟨(R u29 Z1565 29),Z6114,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2326 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5259 u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1825,Z6578,Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z931,(R (R Z5321 u20 20) u22 22),Z931,Z931⟩,⟨Z1847,(R Z6670 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4515 u32 32),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5511 u23 23),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),Z6844,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u106 Z2978 106),Z7733,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z488,(R Z4973 u23 23),Z488,Z488⟩,⟨Z1450,(R Z5738 u32 32),Z1450,Z1450⟩,⟨Z2224,(R (R Z7078 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3337,Z7840,Z3337,Z3337⟩⟩,⟨⟨Z594,(R Z5139 u32 32),Z594,Z594⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6311 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2386 45),(R Z7382 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4247,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,(R Z5358 u20 20),Z985,Z985⟩,⟨Z1863,Z6750,Z1863,Z1863⟩,⟨(R Z2678 u124 124),Z7547,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z291,Z4583,Z291,Z291⟩,⟨Z1347,(R Z5542 u23 23),Z1347,Z1347⟩,⟨(R u8 Z2048 8),Z6861,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z3049 u124 124),Z7750,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,Z5019,Z512,Z512⟩,⟨(R u29 Z1476 29),Z5974,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2251,Z7145,Z2251,Z2251⟩,Z3452⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5203 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u106 Z1753 106),Z6366,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2484 u80 80) u111 111),(R (R Z7434 u16 16) u80 80),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4336 u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1039,(R (R Z5422 u22 22) u23 23),Z1039,Z1039⟩,⟨Z1936,(R (R Z6780 u16 16) u80 80),Z1936,Z1936⟩,⟨Z2778,Z7600,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z344 103),Z4908,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1383,(R Z5603 u32 32),Z1383,Z1383⟩,⟨(R u106 Z2165 106),(R Z6882 u64 64),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z3158,Z7780,Z3158,Z3158⟩⟩,⟨⟨Z546,(R Z5078 u20 20),Z546,Z546⟩,⟨(R u29 Z1510 29),Z6046,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2286,(R (R Z7200 u16 16) u80 80),Z2286,Z2286⟩,Z3505⟩,⟨⟨Z724,Z5235,Z724,Z724⟩,⟨Z1800,Z6546,Z1800,Z1800⟩,⟨(R u113 Z2518 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4403 u23 23),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1144 u88 88),(R Z5452 u22 22),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1965,Z6803,Z1965,Z1965⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7703,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4943 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,Z5663,Z1408,Z1408⟩,⟨(R u106 Z2186 106),(R Z7015 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7808,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z565,(R Z5105 u23 23),Z565,Z565⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6138,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2332 45),(R (R Z7300 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3639⟩,⟨⟨Z883,Z5268,Z883,Z883⟩,⟨Z1829,Z6587,Z1829,Z1829⟩,⟨(R u113 Z2553 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4191 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z936,(R (R Z5328 u20 20) u23 23),Z936,Z936⟩,⟨Z1851,Z6731,Z1851,Z1851⟩,⟨(R u113 Z2613 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4531 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R Z5519 u23 23),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2022 103),Z6849,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2990,Z7737,Z2990,Z2990⟩⟩,⟨⟨(R u106 Z495 106),Z4981,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1460,Z5759,Z1460,Z1460⟩,⟨Z2231,(R Z7094 u64 64),Z2231,Z2231⟩,⟨Z3352,(R Z7847 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z605,Z5152,Z605,Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6322 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2456 u64 64),(R (R Z7404 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4273 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,(R (R Z5371 u20 20) u32 32),Z1018,Z1018⟩,⟨Z1867,Z6759,Z1867,Z1867⟩,⟨(R u113 Z2708 113),(R Z7556 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u72 72),Z4602,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1354,(R Z5554 u23 23),Z1354,Z1354⟩,⟨(R u103 Z2058 103),Z6865,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u60 Z3060 60),(R Z7762 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z524,Z5042,Z524,Z524⟩,⟨(R u93 Z1485 93),Z5994,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2261 60),Z7158,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3458⟩,⟨⟨Z671,(R Z5210 u22 22),Z671,Z671⟩,⟨(R u106 Z1758 106),Z6390,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2506 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4352 u22 22),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R Z5431 u22 22),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,(R (R Z6785 u16 16) u80 80),Z1945,Z1945⟩,⟨(R Z2782 u120 120),Z7609,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4916,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1389,Z5612,Z1389,Z1389⟩,⟨(R u106 Z2172 106),(R (R Z6936 u16 16) u80 80),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3182 u64 64),(R Z7786 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z551,(R (R Z5088 u22 22) u23 23),Z551,Z551⟩,⟨(R u93 Z1530 93),Z6070,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2300 45),Z7249,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3566⟩,⟨⟨(R Z748 u16 16),Z5241,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1815,Z6559,Z1815,Z1815⟩,⟨(R u49 Z2525 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z4063 u22 22)⟩⟩,⟨⟨⟨Z175,(R Z4428 u32 32),Z175,Z175⟩,⟨Z1186,(R (R Z5459 u22 22) u32 32),Z1186,Z1186⟩,⟨Z1969,Z6810,Z1969,Z1969⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7709,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4953 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5675,Z1412,Z1412⟩,⟨Z2197,(R (R Z7053 u16 16) u80 80),Z2197,Z2197⟩,⟨(R u127 Z3293 127),Z7818,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z573,(R Z5113 u23 23),Z573,Z573⟩,⟨(R u93 Z1593 93),Z6154,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3645⟩,⟨⟨(R Z907 u20 20),Z5279,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1833,Z6603,Z1833,Z1833⟩,⟨(R u113 Z2557 113),(R (R Z7470 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,Z5305,Z923,Z923⟩,⟨Z1838,Z6631,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z183,Z4452,Z183,Z183⟩,⟨(R Z1196 u88 88),(R Z5476 u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1975,Z6831,Z1975,Z1975⟩,⟨(R u113 Z2928 113),Z7715,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z462,(R Z4960 u22 22),Z462,Z462⟩,⟨(R u60 Z1429 60),(R Z5708 u32 32),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2211,(R (R Z7071 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3318,(R Z7829 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z581,(R Z5127 u32 32),Z581,Z581⟩,⟨(R (R Z1653 u80 80) u88 88),Z6210,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z7347,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4212 u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,(R (R Z5338 u20 20) u23 23),Z967,Z967⟩,⟨Z1856,Z6741,Z1856,Z1856⟩,⟨Z2628,Z7527,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z251 8),(R Z4548 u32 32),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1322,(R Z5527 u23 23),Z1322,Z1322⟩,⟨(R (R u103 Z2029 103) u111 111),Z6854,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u60 Z3008 60),Z7743,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u106 Z500 106),(R Z5002 u32 32),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1465 u124 124),Z5805,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2240 u111 111),(R Z7127 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3417⟩,⟨⟨(R Z613 u80 80),Z5181,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1734 u42 42),(R (R Z6334 u16 16) u80 80),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7413 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4316 u22 22) u23 23),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,(R Z5388 u20 20),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6770,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2734,(R Z7587 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z300,Z4687,Z300,Z300⟩,⟨Z1359,(R Z5587 u32 32),Z1359,Z1359⟩,⟨(R u45 Z2096 45),(R Z6873 u64 64),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z3068 60),Z7771,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z536,Z5060,Z536,Z536⟩,⟨(R u93 Z1491 93),Z6014,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u106 Z2272 106),(R Z7187 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3488⟩,⟨⟨Z696,(R Z5217 u22 22),Z696,Z696⟩,⟨(R Z1787 u39 39),Z6430,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2511 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4379 u23 23) u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,(R Z5438 u22 22),Z1091,Z1091⟩,⟨Z1956,(R (R Z6791 u16 16) u80 80),Z1956,Z1956⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7626 u64 64),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4927,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1396,Z5638,Z1396,Z1396⟩,⟨(R u106 Z2178 106),(R (R Z6941 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3206 u125 125),Z7797,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z558,(R Z5093 u22 22),Z558,Z558⟩,⟨(R u93 Z1535 93),Z6090,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2317 109),(R Z7277 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3579⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z5249,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1822,Z6571,Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z4080 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R (R (R Z5316 u20 20) u22 22) u32 32),Z927,Z927⟩,⟨Z1844,(R Z6650 u64 64),Z1844,Z1844⟩,⟨(R u49 Z2590 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4479,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1200,(R Z5501 u22 22),Z1200,Z1200⟩,⟨(R u103 Z2007 103),Z6841,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2946,(R Z7726 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z483 u42 42),(R Z4967 u23 23),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1444,(R Z5719 u32 32),Z1444,Z1444⟩,⟨Z2217,(R (R Z7075 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3328,Z7833,Z3328,Z3328⟩⟩,⟨⟨(R Z590 u16 16),Z5133,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6294 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u109 Z2364 109),(R Z7369 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4220,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z979,(R (R Z5352 u20 20) u32 32),Z979,Z979⟩,⟨Z1860,Z6746,Z1860,Z1860⟩,⟨(R (R Z2675 u120 120) u124 124),Z7535,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z282,Z4569,Z282,Z282⟩,⟨Z1329,(R (R Z5536 u23 23) u32 32),Z1329,Z1329⟩,⟨(R u8 Z2045 8),Z6858,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u127 Z3042 127),(R Z7747 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z5010 u32 32),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1472 29),Z5958,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2248 60),Z7138,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3434⟩,⟨⟨(R Z617 u80 80),(R Z5195 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u106 Z1749 106),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2478,(R (R Z7419 u16 16) u80 80),Z2478,Z2478⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4333 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R (R Z5418 u22 22) u23 23),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6775,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,(R Z7596 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u103 Z341 103),(R Z4905 u20 20),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,(R Z5598 u32 32),Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6878,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7776,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z543,Z5068,Z543,Z543⟩,⟨(R (R u93 Z1499 93) u125 125),Z6030,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u106 Z2279 106),(R (R Z7195 u16 16) u80 80),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3496⟩,⟨⟨(R Z720 u80 80),(R Z5229 u23 23),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z1796 103),Z6538,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2515 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4388 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1140,(R Z5445 u22 22),Z1140,Z1140⟩,⟨Z1962,Z6799,Z1962,Z1962⟩,⟨(R u127 Z2831 127),(R Z7696 u64 64),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4937 u20 20) u22 22),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1404,(R Z5654 u32 32),Z1404,Z1404⟩,⟨(R u106 Z2183 106),Z7001,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3242 127),(R Z7802 u64 64),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z562,(R Z5102 u23 23),Z562,Z562⟩,⟨(R u93 Z1580 93),Z6118,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z7297 u16 16) u80 80),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5262 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1826,Z6579,Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4171,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z932,(R (R Z5322 u20 20) u22 22),Z932,Z932⟩,⟨Z1848,(R (R Z6716 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u113 Z2604 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4516 u32 32),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R Z5512 u23 23),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),Z6845,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2979,Z7734,Z2979,Z2979⟩⟩,⟨⟨(R u106 Z489 106),(R Z4974 u23 23),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1451,(R Z5741 u32 32),Z1451,Z1451⟩,⟨Z2225,(R (R Z7080 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3339,(R Z7841 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z599,(R Z5142 u32 32),Z599,Z599⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6314 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2395 45),(R Z7394 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4254 u20 20) u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R Z5364 u20 20) u32 32),Z986,Z986⟩,⟨Z1864,Z6751,Z1864,Z1864⟩,⟨(R (R Z2679 u120 120) u124 124),Z7549,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z292,Z4584,Z292,Z292⟩,⟨Z1348,(R Z5546 u23 23),Z1348,Z1348⟩,⟨(R u56 (R u8 Z2049 8) 56),(R Z6862 u64 64),(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u60 Z3054 60),(R Z7753 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z518,Z5023,Z518,Z518⟩,⟨(R u29 Z1478 29),Z5978,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u60 Z2252 60),Z7155,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3454⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5206 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1754,Z6374,Z1754,Z1754⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7435 u16 16) u80 80),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4345 u22 22),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1040 u88 88),(R (R Z5425 u22 22) u23 23),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1937,(R (R Z6782 u16 16) u80 80),Z1937,Z1937⟩,⟨Z2779,Z7601,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z345 103),(R Z4910 u32 32),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1384,(R Z5606 u32 32),Z1384,Z1384⟩,⟨(R u106 Z2166 106),(R (R Z6886 u16 16) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3179 u64 64),(R Z7781 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z547,(R Z5079 u20 20),Z547,Z547⟩,⟨(R u93 Z1527 93),Z6058,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2293 u124 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3506⟩,⟨⟨(R Z745 u16 16),(R Z5236 u32 32),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u103 Z1808 103),Z6547,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2519 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4051⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4404 u23 23),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1145 u88 88),(R (R Z5454 u22 22) u32 32),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,(R Z6805 u64 64),Z1966,Z1966⟩,⟨(R u56 Z2846 56),(R Z7704 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4947 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1409,Z5666,Z1409,Z1409⟩,⟨(R u106 Z2187 106),(R Z7021 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7809,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨Z567,(R Z5106 u23 23),Z567,Z567⟩,⟨(R u93 Z1590 93),Z6142,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2333 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3641⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z5271,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1830,Z6591,Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4200 u23 23),Z35,Z35⟩,⟨(R (R Z957 u20 20) u23 23),(R (R (R Z5329 u20 20) u23 23) u32 32),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1852,Z6732,Z1852,Z1852⟩,⟨(R u113 Z2614 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4534 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1299 93),(R (R Z5521 u23 23) u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u103 Z2024 103) u111 111),Z6850,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R u106 Z2991 106),Z7738,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z496,Z4986,Z496,Z496⟩,⟨(R Z1461 u124 124),Z5774,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2235,Z7097,Z2235,Z2235⟩,⟨Z3357,(R Z7850 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z606,Z5159,Z606,Z606⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6323 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2457 u16 16),(R (R Z7406 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4277 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R Z5376 u20 20),Z1019,Z1019⟩,⟨Z1868,Z6760,Z1868,Z1868⟩,⟨(R u113 Z2713 113),(R Z7560 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4603,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1355,(R Z5557 u23 23),Z1355,Z1355⟩,⟨(R u103 Z2061 103),Z6867,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u60 Z3061 60),(R Z7765 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z525,Z5045,Z525,Z525⟩,⟨(R u93 Z1486 93),Z5998,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2262 60),(R Z7166 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3460⟩,⟨⟨(R Z692 u16 16),(R (R Z5211 u22 22) u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1761,Z6410,Z1761,Z1761⟩,⟨(R u113 Z2507 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4363 u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z5432 u22 22) u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1946,(R (R Z6786 u16 16) u80 80),Z1946,Z1946⟩,⟨(R Z2783 u120 120),Z7613,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4919,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1391,Z5615,Z1391,Z1391⟩,⟨(R u106 Z2174 106),(R (R Z6937 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3183,Z7788,Z3183,Z3183⟩⟩,⟨⟨Z554,(R Z5089 u22 22),Z554,Z554⟩,⟨(R u93 Z1531 93),Z6074,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2303 45),Z7257,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3569⟩,⟨⟨Z750,Z5242,Z750,Z750⟩,⟨Z1818,Z6563,Z1818,Z1818⟩,⟨(R u49 Z2526 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z4068 u23 23)⟩⟩,⟨⟨⟨Z176,Z4435,Z176,Z176⟩,⟨Z1187,(R (R Z5462 u22 22) u32 32),Z1187,Z1187⟩,⟨Z1970,Z6811,Z1970,Z1970⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7710,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4954 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,Z5678,Z1413,Z1413⟩,⟨Z2198,Z7058,Z2198,Z2198⟩,⟨(R u127 Z3294 127),Z7820,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z574,Z5118,Z574,Z574⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6174 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7323,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,Z3649⟩,⟨⟨(R Z908 u22 22),Z5280,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1834,Z6606,Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4128 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28961 ok28961)
